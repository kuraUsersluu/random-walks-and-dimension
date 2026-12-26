import RandomWalks.PowerKernel
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

/-! A real Hilbert space in the coordinates of an orthonormal basis.
Neither the space nor the indexing set is assumed finite-dimensional.
-/

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {Q : E →L[ℝ] E}

def entry (e : V → E) (Q : E →L[ℝ] E) (x y : V) : ℝ := ⟪e x, Q (e y)⟫

lemma finite_norm (he : Orthonormal ℝ e) (g : V → ℝ) (T : Finset V) :
    ‖∑ i ∈ T, g i • e i‖ ^ 2 = ∑ i ∈ T, g i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, he.inner_sum]
  simp only [starRingEnd_apply, star_trivial, sq]

lemma finite_form (e : V → E) (A : E →L[ℝ] E) (T : Finset V) (g : V → ℝ) :
    ⟪∑ i ∈ T, g i • e i, A (∑ i ∈ T, g i • e i)⟫ =
      ∑ x ∈ T, g x * ∑ y ∈ T, entry e A x y * g y := by
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, inner_sum,
    real_inner_smul_right, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma symm_pow (hQ : Q.IsSymmetric) (n : ℕ) : (Q ^ n).IsSymmetric := by
  rw [ContinuousLinearMap.coe_pow]
  exact hQ.pow n

lemma symm_entry (hQ : Q.IsSymmetric) (n : ℕ) (x y : V) :
    entry e (Q^n) x y = entry e (Q^n) y x := by
  rw [entry, entry, ← (symm_pow hQ n).apply_clm, real_inner_comm]

/-- Expansion over all intermediate vertices. -/
lemma compose (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (A B : E →L[ℝ] E) (x y : V) :
    HasSum (fun z => entry e A x z * entry e B z y) (entry e (A*B) x y) := by
  have h := (innerSL ℝ (e x)).hasSum (A.hasSum (hb (B (e y))))
  simpa only [entry, ContinuousLinearMap.mul_apply, innerSL_apply_apply,
    map_smul, real_inner_smul_right, smul_eq_mul, mul_comm] using h

lemma nonneg_pow (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hn : ∀ x y, 0 ≤ entry e Q x y) (i : ℕ) (x y : V) :
    0 ≤ entry e (Q^i) x y := by
  classical
  induction i generalizing x with
  | zero =>
    rw [entry, pow_zero, ContinuousLinearMap.one_apply, orthonormal_iff_ite.mp he]
    split <;> norm_num
  | succ i ih =>
    rw [pow_succ']
    exact HasSum.nonneg (fun z => mul_nonneg (hn x z) (ih z)) (compose hb Q (Q^i) x y)

lemma norm_pow_apply (h1 : ‖Q‖ = 1) (n : ℕ) (v : E) : ‖(Q^n) v‖ ≤ ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact (Q.le_opNorm _).trans (by rw [h1, one_mul]; exact ih)

lemma form_le (h1 : ‖Q‖ = 1) (n : ℕ) (v : E) : ⟪v,(Q^n) v⟫ ≤ ‖v‖ ^ 2 :=
  (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_pow_apply h1 n v) (norm_nonneg v)).trans_eq (sq _).symm)

/-- A positive contraction dominates its square as a quadratic form. -/
lemma square_le (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1) (v : E) :
    ‖Q v‖ ^ 2 ≤ ⟪v,Q v⟫ := by
  have he := hp (v-Q v)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hQ.apply_clm v (Q v),
    real_inner_self_eq_norm_sq] at he
  have hl := form_le h1 1 (Q v)
  rw [pow_one] at hl
  linarith

lemma reduce_two (hQ : Q.IsSymmetric) (v : E) (n : ℕ) :
    ⟪v,(Q^(n+2)) v⟫ = ⟪Q v,(Q^n) (Q v)⟫ := by
  rw [pow_succ' Q (n+1), pow_succ Q n, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, ← hQ.apply_clm]

lemma positive_pow (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (n : ℕ) (v : E) :
    0 ≤ ⟪v,(Q^n) v⟫ := by
  induction n using Nat.twoStepInduction generalizing v with
  | zero => simp
  | one => simpa only [pow_one] using hp v
  | more n ih _ => rw [reduce_two hQ]; exact ih _

lemma antitone (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1) (v : E) :
    Antitone (fun i : ℕ => ⟪v,(Q^i) v⟫) := by
  apply antitone_nat_of_succ_le
  intro n
  change ⟪v,(Q^(n+1)) v⟫ ≤ ⟪v,(Q^n) v⟫
  induction n using Nat.twoStepInduction generalizing v with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
    exact form_le h1 1 v
  | one =>
    rw [reduce_two hQ v 0, pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq,
      pow_one]
    exact square_le hQ hp h1 v
  | more n ih _ =>
    rw [reduce_two hQ v (n+1), reduce_two hQ v n]
    exact ih _

/-- Finite Fourier sums approximate a vector with Rayleigh quotient
above d. It suffices to know d<1, so the norm need not be attained. -/
lemma top_finite (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (d : ℝ) (hd : d < 1) :
    ∃ (T : Finset V) (u : V → ℝ), (∑ i ∈ T, u i ^ 2) = 1 ∧
      d ≤ ∑ x ∈ T, u x * ∑ y ∈ T, entry e Q x y * u y := by
  let r := max d 0
  have hr : r < 1 := max_lt hd zero_lt_one
  have hr0 : 0 ≤ r := le_max_right _ _
  have hx : ∃ v, r * ‖v‖^2 < ⟪v,Q v⟫ := by
    by_contra! h
    have hle : ‖Q‖ ≤ r := by
      rw [Q.norm_eq_iSup_rayleighQuotient hQ]
      apply ciSup_le
      intro v
      by_cases hv : v = 0
      · simp only [hv, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
        exact hr0
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf,
        RCLike.re_to_real, real_inner_comm v (Q v), abs_of_nonneg (div_nonneg (hp v)
          (sq_nonneg _)), div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)]
      exact h v
    exact hr.not_ge (h1 ▸ hle)
  obtain ⟨v,hv⟩ := hx
  let g : V → ℝ := fun z => ⟪e z,v⟫
  let u : Finset V → E := fun T => ∑ z ∈ T, g z • e z
  have hu : Tendsto u atTop (𝓝 v) := hb v
  have ht := (hu.norm.pow 2).const_mul r
  have ht' := hu.inner (𝕜 := ℝ) ((Q.continuous.tendsto v).comp hu)
  have hm : ∃ T, r * ‖u T‖^2 < ⟪u T,Q (u T)⟫ := by
    by_contra! h
    exact hv.not_ge (le_of_tendsto_of_tendsto' ht' ht h)
  obtain ⟨T,hT⟩ := hm
  change r * ‖u T‖ ^ 2 < ⟪u T,Q (u T)⟫ at hT
  have hn : 0 < ‖u T‖ := norm_pos_iff.mpr (by
    intro hz
    rw [hz, norm_zero, inner_zero_left] at hT
    norm_num at hT)
  let c := ‖u T‖⁻¹
  have hc : c^2 * ‖u T‖^2 = 1 := by
    unfold c
    rw [inv_pow, inv_mul_cancel₀ (pow_pos hn 2).ne']
  refine ⟨T, fun i => c * g i, ?_, ?_⟩
  · simp only [mul_pow, ← mul_sum, ← finite_norm he]
    exact hc
  · rw [← finite_form]
    simp only [mul_smul, ← smul_sum, map_smul, real_inner_smul_left, real_inner_smul_right]
    change d ≤ c * (c * ⟪u T,Q (u T)⟫)
    have hle : d ≤ r := le_max_left _ _
    linarith only [hle, mul_le_mul_of_nonneg_left hT.le (sq_nonneg c),
      congrArg (fun x : ℝ => r*x) hc]

end HilbertKernel
end RandomWalks
