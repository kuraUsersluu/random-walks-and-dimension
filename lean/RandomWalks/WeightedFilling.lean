import RandomWalks.Weighted

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
variable {V : Type*} (G : Weighted V) (o : V) {v : ℝ}

/-- Cumulative density of departures at times 0 through n−1 when
the terminal allowance at each site is used as soon as possible. -/
def fill (v : ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (G.source o x + G.P (fill v n) x - 1/v)

lemma fill_nonneg (v : ℝ) (n : ℕ) (x : V) : 0 ≤ G.fill o v n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

lemma fill_mono (v : ℝ) (x : V) : Monotone (fun n => G.fill o v n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact G.fill_nonneg o v _ _
  | succ n ih =>
    rw [fill,fill]
    exact max_le_max le_rfl
      (sub_le_sub (add_le_add le_rfl (G.P_mono ih x)) le_rfl)

lemma fill_cap (v : ℝ) (n : ℕ) (x : V) :
    G.source o x+G.P (G.fill o v n) x-G.fill o v (n+1) x ≤ 1/v := by
  rw [fill]
  exact sub_le_comm.mp (le_max_right _ _)

lemma fill_pos (v : ℝ) (n : ℕ) {x : V} (h : 0 < G.fill o v n x) :
    G.fill o v n x + 1/v ≤ G.source o x + G.P (G.fill o v n) x := by
  have ht := G.fill_mono o v x (Nat.le_succ n)
  change G.fill o v n x ≤ G.fill o v (n+1) x at ht
  rw [fill] at ht
  exact (le_sub_iff_add_le.mp ((le_max_iff.mp ht).resolve_left h.not_ge))

lemma fill_finite (hv : 0 < v) (n : ℕ) :
    ∃ S : Finset V, ∀ x, x ∈ S ↔ 0 < G.fill o v n x := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp [fill]⟩
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih
    let B := insert o (S.biUnion G.nbr)
    refine ⟨B.filter (fun x => 0 < G.fill o v (n+1) x),?_⟩
    intro x
    rw [mem_filter,and_iff_right_iff_imp]
    intro hp
    by_contra he
    have hx : x ≠ o := fun h => he (mem_insert.mpr (Or.inl h))
    have hz : G.P (G.fill o v n) x = 0 := by
      apply (G.P_congr (g := fun _ => 0) ?_).trans (G.P_constant 0 x)
      intro y hy
      apply le_antisymm _ (G.fill_nonneg o v n y)
      by_contra! ht
      exact he (mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨y,(hS y).mpr ht,G.undirected hy⟩)))
    rw [fill,source,if_neg hx,hz] at hp
    simp at hp
    exact hp.not_ge hv.le

theorem fill_mass (hv : 0 < v) {n : ℕ} {S : Finset V}
    (hS : ∀ x, x ∈ S ↔ 0 < G.fill o v n x) :
    ∑ x ∈ S, G.m x ≤ v := by
  have h := sum_le_sum (s := S) (fun x hx => mul_le_mul_of_nonneg_left
    (G.fill_pos o v n ((hS x).mp hx)) (G.mpos x).le)
  simp only [mul_add,sum_add_distrib,←sum_mul] at h
  have hz (x : V) (hx : x ∉ S) : G.fill o v n x = 0 :=
    le_antisymm (le_of_not_gt (mt (hS x).mpr hx)) (G.fill_nonneg o v n x)
  have ht : (∑ x ∈ S, G.m x)*(1/v) ≤ 1 := by
    linarith only [h,G.source_sum o S,G.sum_bound (G.fill_nonneg o v n) hz]
  rwa [←mul_div_assoc,mul_one,div_le_one hv] at ht

/-- The global union of all occupied sets is already attained after
finitely many iterations. -/
theorem fill_domain (hv : 0 < v) :
    ∃ S : Finset V, (∑ x ∈ S, G.m x) ≤ v ∧
      ∀ x, x ∈ S ↔ ∃ n, 0 < G.fill o v n x := by
  classical
  choose S hS using G.fill_finite o hv
  obtain ⟨N,hN⟩ := exists_nat_gt v
  have hb (n : ℕ) : (S n).card < N := by
    have hc : ((S n).card:ℝ) ≤ ∑ x ∈ S n, G.m x := by
      simpa using sum_le_sum (s := S n) (fun x _ => G.mass x)
    exact_mod_cast ((hc.trans (G.fill_mass o hv (hS n))).trans_lt hN)
  let L := (range N).filter (fun m => ∃ k, (S k).card=m)
  have hm (n : ℕ) : (S n).card ∈ L := mem_filter.mpr ⟨mem_range.mpr (hb n),n,rfl⟩
  have ht : L.Nonempty := ⟨_,hm 0⟩
  obtain ⟨k,hk⟩ := (mem_filter.mp (L.max'_mem ht)).2
  refine ⟨S k,G.fill_mass o hv (hS k),?_⟩
  intro x
  constructor
  · exact fun hx => ⟨k,(hS k x).mp hx⟩
  rintro ⟨n,hn⟩
  have hs : S k ⊆ S (n+k) := fun y hy => (hS _ _).mpr
    (((hS k y).mp hy).trans_le (G.fill_mono o v y (Nat.le_add_left k n)))
  have hu : (S (n+k)).card ≤ (S k).card := by rw [hk]; exact L.le_max' _ (hm _)
  rw [eq_of_subset_of_card_le hs hu]
  exact (hS _ _).mpr (hn.trans_le (G.fill_mono o v x (Nat.le_add_right n k)))

end RandomWalks.Weighted
