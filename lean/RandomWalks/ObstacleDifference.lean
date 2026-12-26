import RandomWalks.ObstacleSubcritical

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {v : ℝ}

def dir (x : E) := ⟪x,x-A.P x⟫

lemma contraction_dir (x : E) : A.dir (A.P x) ≤ A.dir x := by
  let y := x-A.P x
  have hy : 0 ≤ ⟪y,y+A.P y⟫ := by
    rw [inner_add_right,real_inner_self_eq_norm_sq]
    have h := (real_inner_le_norm y (-A.P y)).trans
      (mul_le_mul_of_nonneg_left ((norm_neg _).trans_le (A.contract_apply y)) (norm_nonneg y))
    rw [inner_neg_right] at h
    linarith only [h]
  unfold y at hy
  simp only [map_sub,inner_add_right,inner_sub_right,inner_sub_left] at hy
  rw [real_inner_comm x (A.P x),←A.symm.apply_clm x (A.P x)] at hy
  simp only [dir,inner_sub_right]
  linarith only [hy]

lemma test_power (x : E) (n : ℕ) : ⟪x,(A.P^n) x-A.P ((A.P^n) x)⟫ ≤ A.dir x := by
  have hi : A.dir ((A.P^n) x) ≤ A.dir x := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (A.contraction_dir _).trans ih
  let y := (A.P^n) x
  have hd := A.energy (x-y)
  change A.dir y ≤ A.dir x at hi
  change ⟪x,y-A.P y⟫ ≤ A.dir x
  simp only [dir,map_sub,inner_sub_left,inner_sub_right] at hd hi ⊢
  rw [real_inner_comm x y,←A.symm.apply_clm x y,real_inner_comm y (A.P x)] at hd
  rw [←A.symm.apply_clm x y,real_inner_comm y (A.P x)]
  linarith only [hd,hi]

lemma difference (x : E) (n : ℕ) : ‖x-(A.P^n) x‖^2 ≤ 2*n*A.dir x := by
  have hs : ⟪x,x-(A.P^n) x⟫ ≤ n*A.dir x := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,inner_sub_right,Nat.cast_succ]
      have ht := A.test_power x k
      rw [inner_sub_right] at ih ht
      linarith only [ih,ht]
  have ht : ‖(A.P^n) x‖ ≤ ‖x‖ := by
    clear hs
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact (A.contract_apply _).trans ih
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm x ((A.P^n) x),real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hs
  linarith only [hs,pow_le_pow_left₀ (norm_nonneg _) ht 2]

/-- A finite difference of two departure densities. It is a single
test vector for every geometric time block. -/
def g (v : ℝ) := (2*v) • (A.u (2*v)-A.u v)

lemma difference_dir (hv : 0 < v) :
    A.dir (A.g v) ≤ 2*v*A.T (2*v) := by
  have hw : 0 < 2*v := by positivity
  have a := A.filled (2*v) hw
  have b := A.filled v hv
  have t := A.test v hv (2*v) hw
  have h := A.test (2*v) hw v hv
  simp only [dir,g,map_smul,←smul_sub,real_inner_smul_left,real_inner_smul_right,
    map_sub,inner_sub_left,inner_sub_right,inner_add_right] at a b t h ⊢
  field_simp at a b t h
  apply mul_le_mul_of_nonneg_left _ hw.le
  linarith only [a,b,t,h,A.cost v hv]

lemma difference_root (hv : 0 < v) : A.T (2*v) ≤ ⟪A.f,A.g v⟫ := by
  have hw : 0 < 2*v := by positivity
  have h := A.U_advance hw
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [g,real_inner_smul_right,inner_sub_right]
  have hx := (div_le_iff₀ hw).mp (le_sub_iff_add_le'.mpr h)
  unfold U at hx
  linarith only [hx]

lemma difference_cost (hv : 0 < v) (n : ℕ) :
    A.T (2*v) ≤ 2*n + ⟪(A.P^n) A.f,A.g v⟫ := by
  have hw : 0 < 2*v := by positivity
  have h := (A.telescope hw n).1
  have t := (A.telescope hv n).2
  rw [g,real_inner_smul_right,inner_sub_right]
  have ht := A.difference_root hv
  rw [g,real_inner_smul_right,inner_sub_right] at ht
  unfold U at h t
  field_simp at t
  linarith only [ht,t,mul_le_mul_of_nonneg_left h hv.le]

lemma block (hv : 0 < v) (n : ℕ) :
    ⟪(A.P^n) A.f,A.g v⟫ - ⟪(A.P^(2*n)) A.f,A.g v⟫ ≤
      2*√(v*A.T (2*v))*√(n * evenPart A.p n) := by
  rw [two_mul n,pow_add,ContinuousLinearMap.mul_apply,
    (HilbertKernel.symm_pow A.symm n).apply_clm ((A.P^n) A.f),←inner_sub_right]
  apply (real_inner_le_norm _ _).trans
  have ht := (A.difference (A.g v) n).trans (mul_le_mul_of_nonneg_left
    (A.difference_dir hv) (by positivity))
  have hp := A.cost (2*v) (by positivity)
  have h := (Real.sqrt_le_sqrt ht)
  rw [sqrt_sq (norm_nonneg _)] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rw [A.even_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

end RandomWalks.Dimension.Obstacle
