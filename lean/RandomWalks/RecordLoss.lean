import RandomWalks.RecordDrop

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2
namespace Clip

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {t A χ γ : ℝ}
    (w : Clip D N t A χ γ) (hd : ∀ x y, 0 ≤ H D 1 x y)

def kept : L2 U :=
  ∑ y : w.S, (w.r y * val w.f y) • delta (y : U)

lemma kept_at (x : w.S) : val w.kept x = w.r x * val w.f x := by
  classical
  rw [kept,←inner_delta,inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp (orthonormal U),Subtype.val_inj,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]

lemma kept_off (x : U) (hx : x ∉ w.S) : val w.kept x = 0 := by
  classical
  rw [kept,←inner_delta,inner_sum]
  apply sum_eq_zero
  intro y _
  have h : x ≠ y := fun eq => hx (eq.symm ▸ y.property)
  rw [real_inner_smul_right,orthonormal_iff_ite.mp (orthonormal U),if_neg h,mul_zero]

lemma kept_le (x : U) : val w.kept x ≤ val w.f x := by
  by_cases hx : x ∈ w.S
  · rw [w.kept_at ⟨x,hx⟩]
    exact mul_le_of_le_one_left (w.nonneg_f _) (w.r_le _)
  · rw [w.kept_off _ hx]; exact w.nonneg_f _

lemma factor (x : w.S) :
    (val (D w.f) x - w.r x * val (D w.f) x)^2 ≤ val (D w.f-w.f) x ^ 2 ∧
    (val w.f x - val w.kept x)^2 ≤ val (D w.f-w.f) x ^ 2 := by
  rw [w.kept_at,val_sub]
  rcases le_total (val w.f x) (val (D w.f) x) with hx | hx
  · have e : w.r x*val (D w.f) x = val w.f x := by
      rw [r,max_eq_right hx,div_mul_cancel₀ _ ((w.pos _ x.property).trans_le hx).ne']
    rw [e]
    refine ⟨le_rfl,pow_le_pow_left₀ (sub_nonneg.mpr (mul_le_of_le_one_left
      (w.nonneg_f _) (w.r_le _))) ?_ 2⟩
    linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hx)
      (sub_nonneg.mpr (w.r_le x)),e]
  · have e : w.r x = 1 := by
      rw [r,max_eq_left hx,div_self (w.pos _ x.property).ne']
    simp [e,sq_nonneg]

lemma kept_error : ‖w.f-w.kept‖ ≤ 2*t := by
  have e : ‖cut w.S w.f-w.kept‖ ≤ ‖D w.f-w.f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [L2.norm_sq,L2.norm_sq]
    apply (summable_sq _).tsum_le_tsum _ (summable_sq _)
    intro x
    rw [val_sub]
    by_cases hx : x ∈ w.S
    · rw [cut_mem _ hx]; exact (w.factor ⟨x,hx⟩).2
    · rw [cut_out _ _ _ hx,w.kept_off _ hx,sub_self]
      simpa using sq_nonneg (val (D w.f - w.f) x)
  have p := dist_triangle w.f (cut w.S w.f) w.kept
  simp only [dist_eq_norm] at p
  linarith only [p,e,w.off,w.err]

def loss (x : w.S) (u : L2 U) : ℝ :=
  val (D u) x - ∑ y : w.S, w.base x y * val u y
include hd in
lemma loss_nonneg (x : w.S) {u : L2 U} (hu : ∀ y, 0 ≤ val u y) :
    0 ≤ w.loss x u := by
  apply sub_nonneg.mpr
  apply le_trans _ (row_lower hd hu w.S x)
  rw [← Finset.sum_coe_sort (f := fun y => H D 1 x y * val u y)]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (w.base_upper hd x y) (hu _)

include hd in
lemma loss_dom (x : w.S) {u v : L2 U} {A : ℝ}
    (ht : ∀ y, val u y ≤ A*val v y) : w.loss x u ≤ A*w.loss x v := by
  have h := w.loss_nonneg hd x (u := A • v - u)
    (fun y => sub_nonneg.mpr (ht y))
  simp only [loss,map_sub,map_smul,val_sub,smul_apply,mul_sub,
    mul_left_comm (w.base x _) A,sum_sub_distrib,←mul_sum] at h
  unfold loss
  linarith only [h]


lemma loss_eq (x : w.S) :
    w.loss x w.f = val (D w.f) x - w.r x * val (D w.kept) x := by
  rw [loss,row_of_finite D w.kept_off,
    ←sum_coe_sort (f := fun y => H D 1 x y * val w.kept y),mul_sum]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [base,w.kept_at]
  ring

include hd in
lemma loss_square (x : w.S) : w.loss x w.f ^ 2 ≤
    2*val (D w.f-w.f) x^2 + 2*val (D (w.f-w.kept)) x^2 := by
  let u := val (D w.f) x - w.r x * val (D w.f) x
  let v := val (D (w.f-w.kept)) x
  have vp : 0 ≤ v := action_nonneg hd (v := w.f-w.kept)
    (fun y => sub_nonneg.mpr (w.kept_le y)) x
  have e : w.loss x w.f = u + w.r x * v := by
    unfold u v
    rw [w.loss_eq,map_sub,val_sub]
    ring
  have h : u^2 ≤ val (D w.f-w.f) x^2 := (w.factor x).1
  rw [e]
  change _ ≤ _ + 2*v^2
  linarith only [sq_nonneg (u-w.r x*v),h,pow_le_pow_left₀
    (mul_nonneg (w.r_pos x).le vp) (mul_le_of_le_one_left vp (w.r_le x)) 2]

def rel (x : w.S) := w.loss x w.f / val w.f x

include hd in
theorem rel_nonneg (x : w.S) : 0 ≤ w.rel x :=
  div_nonneg (w.loss_nonneg hd x w.nonneg_f) (w.pos _ x.property).le

include hd in
theorem rel_square (hn : ‖D‖ ≤ 2) :
    ∑ x : w.S, val w.f x ^ 2 * w.rel x ^ 2 ≤ (6*t)^2 := by
  have e (x : w.S) : val w.f x^2 * w.rel x^2 = w.loss x w.f ^ 2 := by
    rw [rel,←mul_pow,mul_div_cancel₀ _ (w.pos _ x.property).ne']
  simp_rw [e]
  apply (sum_le_sum fun x _ => w.loss_square hd x).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,
    sum_coe_sort (f := fun x => val (D w.f-w.f) x^2),
    sum_coe_sort (f := fun x => val (D (w.f-w.kept)) x^2)]
  have h : ‖D (w.f-w.kept)‖ ≤ 4*t := (D.le_opNorm _).trans
    ((mul_le_mul hn w.kept_error (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  linarith only [(square_sum (D w.f-w.f) w.S).trans (pow_le_pow_left₀ (norm_nonneg _) w.err 2),
    (square_sum (D (w.f-w.kept)) w.S).trans (pow_le_pow_left₀ (norm_nonneg _) h 2),
    sq_nonneg t]

end Clip
end Interval
end Counting
end RandomWalks
