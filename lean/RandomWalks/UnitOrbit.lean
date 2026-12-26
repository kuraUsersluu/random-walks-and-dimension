import RandomWalks.UnitRate

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2 HilbertKernel ReturnTail

lemma scale_small {m n : ℕ} (hm : 1 ≤ m) (hn : 8 ≤ n) (hs : m^72 ≤ n)
    {C η : ℝ} (hC : 0 < C) (hp : 0 < η) (hk : (16*C/η)^2 ≤ n) :
    C*m/(n/8:ℕ) ≤ η := by
  have np : 0 < ((n/8:ℕ):ℝ) := by exact_mod_cast (show 0 < n/8 by omega)
  have nle : (n:ℝ) ≤ 16*(n/8:ℕ) := by exact_mod_cast (show n ≤ 16*(n/8) by omega)
  have u : (m:ℝ) ≤ √n :=
    le_sqrt_of_sq_le (by exact_mod_cast ((Nat.pow_le_pow_right hm
      (by norm_num : 2 ≤ 72)).trans hs))
  have v := (div_le_iff₀ hp).mp (le_sqrt_of_sq_le hk)
  rw [div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_left u hC.le,
    mul_le_mul_of_nonneg_right v (sqrt_nonneg n),
    mul_le_mul_of_nonneg_left nle hp.le,congrArg (fun x => x*η) (sq_sqrt (Nat.cast_nonneg n))]

variable {U : Type*} {Q : L2 U →L[ℝ] L2 U} {o : U} {s : ℝ}
    (hQ : Q.IsSymmetric) (hq : ∀ x y, 0 ≤ H Q 1 x y)
    (h : Tilt.Moments (moment Q (delta o))) (hs : 0 < s)

include hQ hq h hs in
theorem unit_clip :
    ∃ ε M : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, Tilt.Record (moment Q (delta o)) Tilt.quad n →
      ∀ m : ℕ, 1 ≤ m → m^72 ≤ n →
        ∃ t : ℝ, 8*t ≤ s^2 ∧ (n/8+1:ℕ)*(6*t) ≤ M*m ∧
          Nonempty (Clip (tiltOp Q (delta o) (2*(n/8))) (n/8) t (ε/m)⁻¹
            (1/m) (s^2/2*(1-exp (-(1/(m:ℝ))/2)))) := by
  have rp := radius_pos
  let ε := s^2/(48*radius)
  have ep : 0 < ε := by unfold ε; positivity
  let C := 8*(1+ε)*radius
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max ((16*C/1)^2) ((16*C/(s^2/8))^2))
  refine ⟨ε,12*C,ep,?_⟩
  filter_upwards [eventually_ge_atTop (8+k)] with n hn hr m hm hmn
  have mp : 0 < (m:ℝ) := by positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let N := n/8
  let b := 1/(m:ℝ)
  let t := C*m/(N:ℝ)
  have bp : 0 < b := by unfold b; positivity
  have bl : b ≤ 1 := (div_le_one mp).mpr hm'
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have np' : 0 < (N:ℝ) := by linarith
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp
    (hk.le.trans (Nat.cast_le.mpr (by omega : k ≤ n)))
  have ht : t ≤ 1 := scale_small hm (by omega : 8 ≤ n) hmn cp (by norm_num) hk₁
  have ht' : t ≤ s^2/8 := scale_small hm (by omega : 8 ≤ n) hmn cp (by positivity) hk₂
  have z : (N:ℝ)*t = C*m := mul_div_cancel₀ _ np'.ne'
  have q : (N:ℝ)*t*b = C := by
    rw [z]
    unfold b
    field_simp
  have e : (1+ε/m)*(2*radius) ≤ (N:ℝ)*(b*(t/4)) := by
    have w := div_le_self ep.le hm'
    have y : C = 8*(1+ε)*radius := rfl
    linarith only [q,y,mul_le_mul_of_nonneg_right w rp.le]
  have e' := e.trans (mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_mul_of_nonneg_right bl tp.le,tp] : b*(t/4) ≤ t/2) np'.le)
  have ec : ε/m*(3*radius) ≤ s^2/2*(1-exp (-b/2))/2 := by
    have w := (unit_beta bp bl).2.2.1
    have y : ε/m*(3*radius) = s^2/2*(b/4)/2 := by
      unfold ε b
      field_simp
      ring
    rw [y]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity))
      (by norm_num)
  refine ⟨t,by linarith only [ht'],?_,column_clip hQ hq h (by omega)
    hr bp (by positivity) ec tp ht e' e⟩
  change ((N+1:ℕ):ℝ)*(6*t) ≤ _
  rw [Nat.cast_succ]
  linarith only [z,mul_le_mul_of_nonneg_right np tp.le]

/-- All the original positive entries in a stochastic finite row
stay uniformly large after the symmetric adjustment. -/
theorem unit_rows (hs : 0 < s) (hr : ∀ x, ∃ T : Finset U,
      (∀ y ∈ T, s ≤ HilbertKernel.entry delta Q x y) ∧
      ∑ y ∈ T, HilbertKernel.entry delta Q x y = 1)
    {j : ℕ} {b : ℝ} (hb : 0 < b) (hd : 4*b ≤ Tilt.d (moment Q (delta o)) j) :
    let D := tiltOp Q (delta o) j
    ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y/(1+b)^2) ∧
      exp (2*b) ≤ ∑ y ∈ T, H D 1 x y/(1+b)^2 := by
  intro D x
  obtain ⟨T,ht,hu⟩ := hr x
  have p : 0 < (1+b)^2 := by positivity
  have e : exp (2*b) ≤ exp (Tilt.d (moment Q (delta o)) j)/(1+b)^2 := by
    rw [le_div_iff₀ p]
    have t : (1+b)^2 ≤ exp (2*b) := by
      rw [two_mul,exp_add,←sq]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp b]) 2
    apply (mul_le_mul_of_nonneg_left t (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith
  refine ⟨T,?_,?_⟩
  · intro y hy
    rw [show D = tiltOp Q (delta o) j from rfl,tilt_one,mul_div_right_comm]
    exact (ht y hy).trans (le_mul_of_one_le_left ((le_trans hs.le (ht y hy)))
      ((one_le_exp_iff.mpr (by positivity : 0 ≤ 2*b)).trans e))
  · simp only [D,tilt_one,←sum_div,←mul_sum,hu,mul_one]
    exact e

end Interval
end Counting
end RandomWalks
