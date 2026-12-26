import RandomWalks.IntervalAverage

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt

def quad (n : ℕ) : ℝ := 1 / (n:ℝ)^2

lemma quad_pos (n : ℕ) (hn : 1 ≤ n) : 0 < quad n := by
  unfold quad
  positivity

theorem quad_window {a : Seq} (h : Moments a) {n : ℕ} (hn : 8 ≤ n)
    (hr : Record a quad n) :
    n*(d a (2*(n/8))-d a n) ≤ 8*log 64 := by
  have hm : (n:ℝ) ≤ 8*((2*(n/8) : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 8*(2*(n/8)) by omega)
  apply record_window h quad_pos hr (by omega) (by omega) hm
  apply log_le_log (div_pos (quad_pos _ (by omega)) (quad_pos _ (by omega)))
  have hp : 0 < ((2*(n/8) : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*(n/8) by omega)
  have hq : 0 < (n:ℝ) := by positivity
  unfold quad
  have u := pow_le_pow_left₀ hq.le hm 2
  field_simp
  linarith only [u]

end Tilt
namespace Counting
namespace Interval
open L2 HilbertKernel

def radius : ℝ := √(exp (8*log 64))

theorem radius_pos : 0 < radius := by unfold radius; positivity

variable {U : Type*} {Q : L2 U →L[ℝ] L2 U} {o : U} {n : ℕ} {δ : ℝ}

theorem record_window (hQ : Q.IsSymmetric) (hq : ∀ x y, 0 ≤ H Q 1 x y)
    (h : Tilt.Moments (moment Q (delta o))) (hn : 8 ≤ n)
    (hr : Tilt.Record (moment Q (delta o)) Tilt.quad n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : 2*radius ≤ (n/8+1:ℕ)*(δ*(δ/16)))
    (hD : ‖tiltOp Q (delta o) (2*(n/8))‖ ≤ 2) :
    Nonempty (Window (tiltOp Q (delta o) (2*(n/8))) (n/8) δ (2*(2*radius))) := by
  let a := moment Q (delta o)
  let N := n/8
  let D := tiltOp Q (delta o) (2*N)
  have hd (x y : U) : 0 ≤ H D 1 x y := by
    rw [H_one,show D = exp (Tilt.d a (2*N)) • Q from rfl,HilbertKernel.entry,
      ContinuousLinearMap.smul_apply,real_inner_smul_right]
    exact mul_nonneg (exp_pos _).le (by simpa only [H_one,HilbertKernel.entry] using hq x y)
  apply orbit_window hd hD hδ hδ' radius_pos (by omega) he (column Q (delta o) N)
  · intro x
    rw [column,smul_apply]
    have t := H_nonneg hq N x o
    rw [H,HilbertKernel.entry,inner_delta] at t
    exact mul_nonneg (by positivity) t
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [column_norm hQ h,one_pow])
  · intro i
    rw [show D = tiltOp Q (delta o) (2*N) from rfl,tilted_inner hQ h]
    exact (one_le_div (Tilt.c_pos h _)).mpr (Tilt.b_min h _ _)
  · intro i hi
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [show D = tiltOp Q (delta o) (2*N) from rfl,tilted_column hQ h,
      radius,sq_sqrt (exp_pos _).le,div_le_iff₀ (Tilt.c_pos h _),mul_comm (exp _)]
    apply (Tilt.b_late h (Nat.le_add_right (2*N) (2*i)) (by omega : 2*N+2*i ≤ n)).trans
    apply mul_le_mul_of_nonneg_left _ (Tilt.c_pos h _).le
    apply exp_le_exp.mpr
    rw [Nat.cast_add,add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : 2*i ≤ n))
      (sub_nonneg.mpr (h.slope (by omega : 2*N ≤ n)))).trans (Tilt.quad_window h hn hr)

end Interval
end Counting
end RandomWalks
