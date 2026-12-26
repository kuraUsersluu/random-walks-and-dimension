import RandomWalks.HilbertKernel

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {Q : E →L[ℝ] E} {B : ℝ}

/-- For every vertex there is a permutation carrying the base point there
and preserving every transition weight. -/
def Transitive (e : V → E) (Q : E →L[ℝ] E) (o : V) : Prop :=
  ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, entry e Q (g y) (g z) = entry e Q y z

lemma preserve_pow (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (g : Equiv.Perm V) (hg : ∀ y z, entry e Q (g y) (g z) = entry e Q y z)
    (i : ℕ) (x y : V) :
    entry e (Q^i) (g x) (g y) = entry e (Q^i) x y := by
  classical
  induction i generalizing x with
  | zero =>
    simp only [pow_zero, entry, ContinuousLinearMap.one_apply, orthonormal_iff_ite.mp he,
      EmbeddingLike.apply_eq_iff_eq]
  | succ i ih =>
    rw [pow_succ', ← (compose hbasis Q (Q^i) (g x) (g y)).tsum_eq,
      ← (compose hbasis Q (Q^i) x y).tsum_eq]
    rw [← g.tsum_eq (fun z => entry e Q (g x) z * entry e (Q^i) z (g y))]
    simp only [hg, ih]

lemma large_entries {f : V → ℝ} (hf : HasSum f B) (hB : 1 < B) :
    ∃ s b : ℝ, 0 < s ∧ 0 < b ∧
      Real.exp (2*b) ≤ ∑' y, if s ≤ f y then f y else 0 := by
  classical
  have ht : Tendsto (fun T : Finset V => ∑ i ∈ T, f i) atTop (𝓝 B) := hf
  obtain ⟨T,hT⟩ := (ht.eventually_const_lt hB).exists
  let S := T.filter (fun i => 0 < f i)
  have hs : 1 < ∑ i ∈ S, f i := by
    refine lt_of_lt_of_le hT ?_
    unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact not_lt.mp ‹_›
  have hne : S.Nonempty := by
    by_contra! hz
    norm_num [hz] at hs
  obtain ⟨y,hy,hmin⟩ := exists_min_image S f hne
  have hy' := (mem_filter.mp hy).2
  refine ⟨f y, Real.log (∑ i ∈ S, f i) / 2, hy', half_pos (Real.log_pos hs), ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_log (lt_trans zero_lt_one hs)]
  let F := fun i => if f y ≤ f i then f i else 0
  have hev : ∀ᶠ i in cofinite, f i < f y :=
    hf.summable.tendsto_cofinite_zero.eventually_lt_const hy'
  have hfin : Function.HasFiniteSupport F := by
    apply (eventually_cofinite.mp hev).subset
    intro x hx
    simp only [Function.mem_support, F, ne_eq] at hx
    exact fun ht => hx (if_neg (not_le.mpr ht))
  have hsum : Summable F := summable_of_hasFiniteSupport hfin
  calc
    _ = ∑ i ∈ S, F i := sum_congr rfl fun i hi => (if_pos (hmin i hi)).symm
    _ ≤ ∑' i, F i := hsum.sum_le_tsum S fun i _ => by
      unfold F
      split
      · exact hy'.le.trans ‹_›
      · exact le_rfl

theorem transitive_decay (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hn : ∀ x y, 0 ≤ entry e Q x y) (o : V)
    (htr : Transitive e Q o) (hr : ∀ x, HasSum (entry e Q x) B) (hB : 1 < B) :
    Summable (fun i : ℕ => entry e (Q^i) o o) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
        (∑' i : ℕ, entry e (Q^(n+i)) o o) ≤ D / √n ∧
          entry e (Q^n) o o ≤ 4 * D / ((n : ℝ) * √n) := by
  have hd (i : ℕ) (x : V) : entry e (Q^i) x x = entry e (Q^i) o o := by
    obtain ⟨g,rfl,hg⟩ := htr x
    exact preserve_pow he hbasis g hg i o o
  obtain ⟨s,b,hs,hb,hl⟩ := large_entries (hr o) hB
  refine decay he hbasis hQ hp h1 hn o hd (fun x => (hr x).summable)
    (fun x => (hr x).tsum_eq.le) hs hb ?_
  intro x
  obtain ⟨g,rfl,hg⟩ := htr x
  rw [← g.tsum_eq (fun y => if s ≤ entry e Q (g o) y then entry e Q (g o) y else 0)]
  simpa only [hg] using hl

lemma stochastic_square (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hn : ∀ x y, 0 ≤ entry e Q x y) (hr : ∀ x, HasSum (entry e Q x) 1)
    (x : V) : HasSum (entry e (Q^2) x) 1 := by
  let F : V × V → ℝ := fun z => entry e Q x z.1 * entry e Q z.1 z.2
  have h (y : V) : HasSum (fun z => F (y,z)) (entry e Q x y) := by
    simpa only [F, mul_one] using (hr y).mul_left (entry e Q x y)
  have hs : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun z => mul_nonneg (hn x z.1) (hn z.1 z.2))).mpr
      ⟨fun y => (h y).summable, ?_⟩
    simp_rw [fun y => (h y).tsum_eq]
    exact (hr x).summable
  have ht : HasSum F 1 := by
    rw [hs.hasSum_iff, hs.tsum_prod]
    simp_rw [fun y => (h y).tsum_eq]
    exact (hr x).tsum_eq
  have ht' := (Equiv.prodComm V V).hasSum_iff.mpr ht
  apply ht'.prod_fiberwise
  intro b
  rw [pow_two]
  exact compose hbasis Q Q x b

end HilbertKernel
end RandomWalks
