import RandomWalks.GraphMinimum

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension

/-- Hilbert space version of the stopping obstacle conditions.
The vector f is the starting density, u v the departure density under
the cap 1/v, and T v its total mass. The terminal density is f-u+Pu.
The tests of the cap are against iterates of f and departure densities.
No discounted Green estimate or heat-kernel exponent is assumed. -/
structure Obstacle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E →L[ℝ] E
  f : E
  u : ℝ → E
  T : ℝ → ℝ
  symm : P.IsSymmetric
  contract : ‖P‖ ≤ 1
  ret : ∀ n : ℕ, 0 ≤ ⟪(P^n) f,f⟫
  cost : ∀ v, 0 < v → 0 ≤ T v
  max_test : ∀ v, 0 < v → ‖u v‖^2 ≤ ⟪f,u v⟫ * T v
  dep : ∀ v, 0 < v → ∀ n : ℕ, 0 ≤ ⟪(P^n) f,u v⟫
  cap : ∀ v, 0 < v → ∀ n : ℕ,
    ⟪(P^n) f,f-u v+P (u v)⟫ ∈ Set.Icc 0 (1/v)
  test : ∀ v, 0 < v → ∀ w, 0 < w →
    ⟪u w,f-u v+P (u v)⟫ ≤ T w / v
  filled : ∀ v, 0 < v → ⟪u v,f-u v+P (u v)⟫ = T v / v

namespace Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {v w : ℝ}

def p (n : ℕ) := ⟪(A.P^n) A.f,A.f⟫
def U (v : ℝ) := ⟪A.f,A.u v⟫
def S (n : ℕ) := ∑ i ∈ range n, A.p i

lemma U_nonneg (hv : 0 < v) : 0 ≤ A.U v := by
  simpa [U] using A.dep v hv 0

lemma contract_apply (x : E) : ‖A.P x‖ ≤ ‖x‖ :=
  (A.P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) A.contract)

lemma even_norm (n : ℕ) : evenPart A.p n = ‖(A.P^n) A.f‖^2 := by
  rw [evenPart,p,←real_inner_self_eq_norm_sq,
    (HilbertKernel.symm_pow A.symm n).apply_clm,
    ←ContinuousLinearMap.mul_apply,←pow_add,two_mul,real_inner_comm]

lemma even_antitone : Antitone (evenPart A.p) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [A.even_norm,A.even_norm,pow_succ' A.P,ContinuousLinearMap.mul_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.contract_apply _) _

lemma energy (x : E) : 0 ≤ ⟪x,x-A.P x⟫ := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sq,sub_nonneg]
  exact (real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left (A.contract_apply _) (norm_nonneg x))

/-- The energy at cap 1/v dominates the value obtained by testing u w. -/
theorem compare (hv : 0 < v) (hw : 0 < w) :
    A.U w + (A.T v - 2*A.T w)/v + A.T w/w ≤ A.U v := by
  have t := A.test v hv w hw
  have a := A.filled v hv
  have b := A.filled w hw
  have d := A.energy (A.u v - A.u w)
  simp only [map_sub,inner_sub_left,inner_sub_right,inner_add_right] at t a b d
  rw [real_inner_comm (A.u w) (A.u v),←A.symm.apply_clm (A.u v) (A.u w),
    real_inner_comm (A.u w) (A.P (A.u v))] at d
  unfold U
  rw [real_inner_comm (A.u v) A.f,real_inner_comm (A.u w) A.f,sub_div,mul_div_assoc]
  linarith only [d,a,b,t]

theorem U_advance (hv : 0 < v) : A.U (v/2) + A.T v/v ≤ A.U v := by
  have ht := A.compare hv (show 0 < v/2 by positivity)
  convert ht using 1
  field_simp
  ring

theorem U_step (hv : 0 < v) : A.U v ≤ A.U (v/2) + 3*(A.T v/v) := by
  have ht := A.compare (show 0 < v/2 by positivity) hv
  have hp := div_nonneg (A.cost (v/2) (by positivity)) hv.le
  rw [div_div_eq_mul_div,mul_comm _ 2,mul_div_assoc,sub_div,mul_div_assoc] at ht
  linarith only [ht,hp]

lemma step (v : ℝ) (n : ℕ) :
    A.S (n+1) + ⟪(A.P^(n+1)) A.f,A.u v⟫ =
    A.S n + ⟪(A.P^n) A.f,A.u v⟫ + ⟪(A.P^n) A.f,A.f-A.u v+A.P (A.u v)⟫ := by
  rw [S,S,sum_range_succ,p,pow_succ',ContinuousLinearMap.mul_apply,
    A.symm.apply_clm,inner_add_right,inner_sub_right]
  ring

lemma telescope (hv : 0 < v) (n : ℕ) :
    A.S n + ⟪(A.P^n) A.f,A.u v⟫ ∈ Set.Icc (A.U v) (A.U v + n/v) := by
  induction n with
  | zero => simp [S,U]
  | succ n ih =>
    rw [A.step,Nat.cast_succ,add_div,←add_assoc]
    exact ⟨le_add_of_le_of_nonneg ih.1 (A.cap v hv n).1,add_le_add ih.2 (A.cap v hv n).2⟩

theorem S_upper (hv : 0 < v) (n : ℕ) : A.S n ≤ A.U v + n/v :=
  (le_add_of_nonneg_right (A.dep v hv n)).trans (A.telescope hv n).2

theorem deficit (hv : 0 < v) (n : ℕ) :
    A.U v - A.S n ≤ ‖(A.P^n) A.f‖ * ‖A.u v‖ := by
  apply le_trans _ (real_inner_le_norm _ _)
  linarith only [(A.telescope hv n).1]

/-- Finite-time lower bound from just two caps. -/
theorem lower (hv : 0 < v) (n : ℕ) (hn : 4*(n:ℝ) ≤ A.T v) :
    A.T v ≤ 4 * v^2 * A.U v * evenPart A.p n := by
  rcases (A.cost v hv).eq_or_lt with h | h
  · rw [←h,A.even_norm]
    have := A.U_nonneg hv
    positivity
  have ht : A.T v ≤ 2*v*(‖(A.P^n) A.f‖ * ‖A.u v‖) := by
    have hu := A.S_upper (show 0 < v/2 by positivity) n
    rw [div_div_eq_mul_div] at hu
    have hx : A.T v/v ≤ 2*(‖(A.P^n) A.f‖ * ‖A.u v‖) := by
      have hz := (div_le_div_of_nonneg_right hn hv.le)
      rw [mul_div_assoc] at hz
      rw [mul_comm _ 2,mul_div_assoc] at hu
      linarith only [hz,A.U_advance hv,hu,A.deficit hv n]
    linarith only [(div_le_iff₀ hv).mp hx]
  apply le_of_mul_le_mul_right _ h
  rw [A.even_norm,←sq]
  calc
    _ ≤ (2*v*(‖(A.P^n) A.f‖ * ‖A.u v‖))^2 := pow_le_pow_left₀ h.le ht _
    _ = (4*v^2*‖(A.P^n) A.f‖^2)*‖A.u v‖^2 := by ring
    _ ≤ (4*v^2*‖(A.P^n) A.f‖^2)*(A.U v*A.T v) :=
      mul_le_mul_of_nonneg_left (A.max_test v hv) (by positivity)
    _ = _ := by ring

end Obstacle
end RandomWalks.Dimension
