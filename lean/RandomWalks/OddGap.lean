import RandomWalks.FirstShift

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Killed

/-! A positive common diagonal at any odd power separates a nonnegative
symmetric contraction from the negative endpoint. The proof needs
only finite sums, followed by the coordinate expansion. -/

open HilbertKernel
variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E} {o : V} {v : E}

lemma gap_finite (he : Orthonormal ℝ e) (hn : ∀ x y, 0 ≤ HilbertKernel.entry e P x y)
    (hc : ∀ x, ⟪x,P x⟫ ≤ ‖x‖^2) {s : ℝ}
    (hd : ∀ x, HilbertKernel.entry e P x x = s) (T : Finset V) (u : V → ℝ) :
    (2*s-1)*‖∑ i ∈ T, u i • e i‖^2 ≤
      ⟪∑ i ∈ T, u i • e i,P (∑ i ∈ T, u i • e i)⟫ := by
  have t := hc (∑ i ∈ T, |u i| • e i)
  rw [finite_form, finite_norm he] at t
  simp only [sq_abs] at t
  rw [finite_form, finite_norm he]
  have h :
      2*s*(∑ i ∈ T, u i ^ 2) ≤
        (∑ x ∈ T, u x * ∑ y ∈ T, HilbertKernel.entry e P x y * u y) +
        (∑ x ∈ T, |u x| * ∑ y ∈ T, HilbertKernel.entry e P x y * |u y|) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply le_trans _ (single_le_sum (a := x) ?_ hx)
    · rw [hd]
      nlinarith only [congrArg (fun z => s*z) (sq_abs (u x))]
    · intro y _
      have d := neg_le_abs (u x * u y)
      rw [abs_mul] at d
      linarith only [mul_le_mul_of_nonneg_left d (hn x y)]
  linarith only [h,t]

lemma gap_power (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hn : ∀ x y, 0 ≤ HilbertKernel.entry e P x y)
    (h1 : ‖P‖ = 1) (ht : Transitive e P o) (m : ℕ) :
    Gap (P^m) (2 * moment P (e o) m) := by
  intro x
  have lim : Tendsto (fun T : Finset V => ∑ i ∈ T, ⟪e i,x⟫ • e i) atTop (𝓝 x) := hb x
  have hi := lim.inner (𝕜 := ℝ) (((P^m).continuous.tendsto x).comp lim)
  exact le_of_tendsto_of_tendsto' ((lim.norm.pow 2).const_mul _) hi
    (fun T => gap_finite he (nonneg_pow he hb hn m) (form_le h1 m)
      (common_diagonal he hb ht m) T (fun i => ⟪e i,x⟫))

lemma norm_approx (h1 : ‖P‖ = 1) (x : E) (m : ℕ) :
    ‖(P^m) x - ((-1 : ℝ)^m) • x‖ ≤ m * ‖P x + x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have eq : (P^(m+1)) x - ((-1 : ℝ)^(m+1)) • x =
        (P^m) (P x + x) - ((P^m) x - ((-1 : ℝ)^m) • x) := by
      rw [map_add, pow_succ, pow_succ, ContinuousLinearMap.mul_apply, mul_neg_one, neg_smul]
      abel
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm ((m:ℝ)*_)]
    exact (norm_sub_le _ _).trans (add_le_add (norm_pow_apply h1 _ _) ih)

lemma gap_root (h1 : ‖P‖ = 1) {k : ℕ} {s : ℝ} (hs : 0 < s)
    (hg : Gap (P^(2*k+1)) (2*s)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Gap P c := by
  let m := 2*k+1
  have mp : (0:ℝ) < m := by unfold m; positivity
  refine ⟨min 1 ((s/m)^2/2), lt_min zero_lt_one (by positivity), min_le_left _ _, fun x => ?_⟩
  have h := norm_approx h1 x (2*k+1)
  rw [pow_succ (-1:ℝ), pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul, sub_neg_eq_add] at h
  have le := (real_inner_le_norm x ((P^m) x + x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [inner_add_right, real_inner_self_eq_norm_sq] at le
  have t : (s/m)*‖x‖ ≤ ‖P x+x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ mp]
    have hG : (2*s-1)*‖x‖^2 ≤ ⟪x,(P^m) x⟫ := hg x
    linarith only [le,hG,mul_nonneg hs.le (sq_nonneg ‖x‖)]
  have u := pow_le_pow_left₀ (mul_nonneg (div_pos hs mp).le (norm_nonneg _)) t 2
  rw [mul_pow, norm_add_sq_real, real_inner_comm x (P x)] at u
  have v := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x) 2
  rw [h1, one_mul] at v
  have w := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) ((s/m)^2/2)) (sq_nonneg ‖x‖)
  linarith only [u,v,w]

lemma gap_kill (hv : ‖v‖ = 1) {c : ℝ} (hc : c ≤ 1) (hg : Gap P c) :
    Gap (kill P v) c := by
  intro x
  rw [kill,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← (erase_symm v).apply_clm]
  exact (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) (erase_norm hv x) 2) (sub_nonpos.mpr hc)).trans
    (hg (erase v x))

end Killed
end RandomWalks
