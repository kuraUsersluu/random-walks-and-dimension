import RandomWalks.GraphHitting

open Finset Filter
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace RegularGraph
open Hitting

variable {V : Type*} (G : RegularGraph V) (o : V)

def ratio : ℝ := ((G.deg:ℝ)-1)⁻¹
def radial (x : V) := G.ratio ^ G.depth o x

/-- Every nonroot vertex has one parent and all its other
neighbors lie one level further away. -/
def treeLevels : Prop :=
  ∀ x, x ≠ o → ∃ y ∈ G.nbr x, G.depth o y + 1 = G.depth o x ∧
    ∀ z ∈ G.nbr x, z ≠ y → G.depth o z = G.depth o x + 1

variable {G o} (hc : G.rooted o) (hd : 3 ≤ G.deg)

include hd in
lemma ratio_bounds : 0 < G.ratio ∧ G.ratio < 1 := by
  have h : (3:ℝ) ≤ G.deg := by exact_mod_cast hd
  have e : 1 < (G.deg:ℝ)-1 := by linarith
  exact ⟨inv_pos.mpr (by linarith : 0 < (G.deg:ℝ)-1),
    (inv_lt_one₀ (by linarith : 0 < (G.deg:ℝ)-1)).mpr e⟩

include hc hd

lemma radial_edge {x y : V} (hy : y ∈ G.nbr x) :
    G.radial o x * G.ratio ≤ G.radial o y := by
  have h := ratio_bounds hd
  rw [radial,radial,←pow_succ]
  exact pow_le_pow_of_le_one h.1.le h.2.le (depth_edge hc hy)

omit hc in
lemma radial_mean [DecidableEq V] {x y : V} (hy : y ∈ G.nbr x) (he : G.depth o y + 1 = G.depth o x) :
    (G.rowAt x).eval (G.radial o) - G.radial o x =
      (∑ z ∈ (G.nbr x).erase y, (G.radial o z-G.radial o x*G.ratio))/(G.deg:ℝ) := by
  classical
  have e : G.radial o x = G.radial o y * G.ratio := by rw [radial,radial,←he,pow_succ]
  have hp : 0 < (G.deg:ℝ) := by exact_mod_cast G.positive
  have hq : 1 < (G.deg:ℝ) := by exact_mod_cast (show 1 < G.deg by omega)
  have h : G.ratio*((G.deg:ℝ)-1) = 1 := inv_mul_cancel₀ (sub_pos.mpr hq).ne'
  rw [at_eval,←add_sum_erase _ _ hy,sum_sub_distrib,sum_const,card_erase_of_mem hy,
    G.regular,nsmul_eq_mul,Nat.cast_sub G.positive,Nat.cast_one]
  field_simp
  linarith only [e,congrArg (fun z => G.radial o y*z) h,congrArg (fun z => G.radial o x*z) h,
    congrArg (fun z => z*((G.deg:ℝ)-1)) e]

lemma radial_sub (x : V) (hx : x ≠ o) : G.radial o x ≤ (G.rowAt x).eval (G.radial o) := by
  classical
  obtain ⟨y,hy,he⟩ := predecessor hc hx
  apply sub_nonneg.mp
  rw [radial_mean hd hy he]
  exact div_nonneg (sum_nonneg fun z hz => sub_nonneg.mpr
    (radial_edge hc hd (mem_erase.mp hz).2)) (Nat.cast_nonneg _)

lemma radial_lower (x : V) : G.radial o x ≤ ever G.rowAt o x := by
  have hr := ratio_bounds hd
  by_contra! hh
  let ε := (G.radial o x-ever G.rowAt o x)/2
  have hp : 0 < ε := by unfold ε; linarith only [hh]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).eventually_lt_const hp).exists
  obtain ⟨S,hS⟩ := finite_ball hc k
  have e : -ε + G.radial o x ≤ ever G.rowAt o x := by
    apply lower G.rowAt o (v := fun z => -ε+G.radial o z)
      (H := fun z => (G.depth o z:ℝ))
    · rw [radial,depth_root hc,pow_zero]
      linarith only [hp]
    · intro z hz
      rw [Row.add]
      exact add_le_add le_rfl (radial_sub hc hd z hz)
    · refine ⟨S,fun z hz => hS z ?_⟩
      by_contra! hn
      have t : G.radial o z ≤ G.ratio^k := pow_le_pow_of_le_one hr.1.le hr.2.le hn.le
      linarith only [hz,t,hk]
    · intro z hz
      obtain ⟨y,hy,he⟩ := predecessor hc hz
      exact ⟨y,Nat.cast_lt.mpr (by omega),G.row_uses hy⟩
  unfold ε at e
  linarith only [hh,e]

omit hd in
lemma radial_root_mean (hs : o ∉ G.nbr o) :
    (G.rowAt o).eval (G.radial o) = G.ratio := by
  have h (x : V) (hx : x ∈ G.nbr o) : G.radial o x = G.ratio := by
    have e := depth_edge hc hx
    rw [depth_root hc] at e
    have hx' : x ≠ o := fun t => hs (t ▸ hx)
    have he := mt (depth_zero hc).mp hx'
    rw [radial,show G.depth o x = 1 by omega,pow_one]
  rw [at_eval,sum_congr rfl h,sum_const,G.regular,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast G.positive.ne'

theorem tree_minimum (hs : o ∉ G.nbr o) : G.ratio ≤ G.q o := by
  rw [G.q_eq,←radial_root_mean hc hs]
  exact (G.rowAt o).mono (radial_lower hc hd)

omit hc in
lemma harmonic_tree (ht : G.treeLevels o) :
    ∀ x, x ≠ o → (G.rowAt x).eval (G.radial o) = G.radial o x := by
  classical
  intro x hx
  obtain ⟨y,hy,he,hz⟩ := ht _ hx
  apply sub_eq_zero.mp
  rw [radial_mean hd hy he,sum_eq_zero,zero_div]
  intro z h
  obtain ⟨hne,hm⟩ := mem_erase.mp h
  rw [radial,radial,hz z hm hne,pow_succ,sub_self]

lemma tree_of_harmonic
    (hh : ∀ x, x ≠ o → (G.rowAt x).eval (G.radial o) = G.radial o x) :
    G.treeLevels o := by
  classical
  intro x hx
  obtain ⟨y,hy,he⟩ := predecessor hc hx
  refine ⟨y,hy,he,?_⟩
  intro z hz hne
  have h := radial_mean hd hy he
  rw [hh x hx,sub_self] at h
  have hp : 0 < (G.deg:ℝ) := by exact_mod_cast G.positive
  rw [eq_div_iff hp.ne',zero_mul] at h
  have ht := single_le_sum (s := (G.nbr x).erase y)
    (f := fun w => G.radial o w-G.radial o x*G.ratio)
    (fun w hw => sub_nonneg.mpr (radial_edge hc hd (mem_erase.mp hw).2))
    (mem_erase.mpr ⟨hne,hz⟩)
  rw [←h] at ht
  have hr := ratio_bounds hd
  apply le_antisymm (depth_edge hc hz)
  by_contra! hne'
  have hle : G.radial o x ≤ G.radial o z :=
    pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.le_of_lt_succ hne')
  have hlt : G.radial o x*G.ratio < G.radial o x :=
    mul_lt_of_lt_one_right (pow_pos hr.1 _) hr.2
  exact (hlt.trans_le hle).not_ge (sub_nonpos.mp ht)

theorem tree_equality (hs : o ∉ G.nbr o) : G.q o = G.ratio ↔ G.treeLevels o := by
  have hr := ratio_bounds hd
  have hr0 : G.radial o o = 1 := by rw [radial,depth_root hc,pow_zero]
  rw [G.q_eq]
  refine ⟨fun he => ?_,fun ht => ?_⟩
  · have h0 : (G.rowAt o).eval (ever G.rowAt o) =
        (G.rowAt o).eval (G.radial o) := he.trans (radial_root_mean hc hs).symm
    have eq (n : ℕ) (x : V) (hn : G.depth o x ≤ n) :
        (G.rowAt x).eval (ever G.rowAt o) = (G.rowAt x).eval (G.radial o) := by
      induction n generalizing x with
      | zero =>
        rw [(depth_zero hc).mp (by omega : G.depth o x = 0)]
        exact h0
      | succ n ih =>
        by_cases hx : x = o
        · rw [hx]; exact h0
        obtain ⟨y,hy,ht⟩ := predecessor hc hx
        have e := ih y (by omega)
        have u := radial_lower hc hd x
        have w : ever G.rowAt o x ≤ G.radial o x := by
          by_contra! hl
          exact (G.row_uses ((G.undirected _ _).mp hy) _ _ (radial_lower hc hd) hl).ne e.symm
        rw [harmonic G.rowAt o hx]
        exact le_antisymm (w.trans (radial_sub hc hd x hx))
          (by rw [←harmonic G.rowAt o hx]; exact (G.rowAt x).mono (radial_lower hc hd))
    apply tree_of_harmonic hc hd
    intro x hx
    have hv : ever G.rowAt o x ≤ G.radial o x := by
      obtain ⟨y,hy,_⟩ := predecessor hc hx
      by_contra! hl
      exact (G.row_uses ((G.undirected _ _).mp hy) _ _ (radial_lower hc hd) hl).ne
        (eq _ y le_rfl).symm
    rw [←eq _ x le_rfl,harmonic G.rowAt o hx]
    exact le_antisymm hv (radial_lower hc hd x)
  · apply le_antisymm _ (by rw [←G.q_eq]; exact tree_minimum hc hd hs)
    rw [←radial_root_mean hc hs]
    exact (G.rowAt o).mono (upper G.rowAt o
      (fun x => pow_nonneg hr.1.le (G.depth o x)) hr0.ge
      (fun x hx => (harmonic_tree hd ht x hx).le))

end RegularGraph
end Counting
end RandomWalks
