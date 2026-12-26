import RandomWalks.IntervalCost

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2
namespace Interval
namespace Window

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {δ M : ℝ}
    (w : Window D N δ M) (hd : ∀ x y, 0 ≤ H D 1 x y) (hδ : 0 < δ)

/-- Loss in a single step when only transitions of the finite set
are kept and their weights are divided by 1+δ. -/
def loss (x : w.S) (u : L2 U) : ℝ :=
  val (D u) x - ∑ y : w.S, w.base x y * val u y

include hd hδ in
lemma loss_nonneg (x : w.S) {u : L2 U} (hu : ∀ y, 0 ≤ val u y) :
    0 ≤ w.loss x u := by
  apply sub_nonneg.mpr
  apply le_trans _ (row_lower hd hu w.S x)
  rw [← Finset.sum_coe_sort (f := fun y => H D 1 x y * val u y)]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (div_le_self (hd _ _) (by linarith)) (hu _)

include hd hδ in
lemma loss_dom (x : w.S) {u v : L2 U} {A : ℝ}
    (ht : ∀ y, val u y ≤ A*val v y) : w.loss x u ≤ A*w.loss x v := by
  have h := w.loss_nonneg hd hδ x (u := A • v - u)
    (fun y => sub_nonneg.mpr (ht y))
  simp only [loss,map_sub,map_smul,val_sub,smul_apply,mul_sub,
    mul_left_comm (w.base x _) A,sum_sub_distrib,←mul_sum] at h
  unfold loss
  linarith only [h]

lemma mean_eq (hD : D.IsSymmetric) (u : L2 U) :
    ∑ x : w.S, val w.f x * w.loss x u =
      ⟪D w.f,u⟫ - (∑ y ∈ w.S, val (D w.f) y * val u y)/(1+δ) := by
  simp only [loss,mul_sub,sum_sub_distrib]
  rw [Finset.sum_coe_sort (f := fun x => val w.f x * val (D u) x),
    ←inner_of_finite w.off,←hD.apply_clm]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [←Finset.sum_coe_sort (f := fun y => val (D w.f) y * val u y),sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [row_of_finite D w.off,←Finset.sum_coe_sort (f := fun i => H D 1 y i * val w.f i),sum_mul,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [base,H_symm hD]
  ring

include hδ in
lemma mean_bound (hD : D.IsSymmetric) {u : L2 U} (hu : ‖u‖ ≤ M) :
    ∑ x : w.S, val w.f x * w.loss x u ≤ 3*δ*M := by
  have t : ⟪D w.f,u⟫ - ⟪w.f,u⟫ ≤ δ*M := by
    rw [←inner_sub_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul w.err hu (norm_nonneg _) hδ.le)
  have b : ⟪w.f,u⟫ ≤ M :=
    (real_inner_le_norm _ _).trans (by rw [w.unit,one_mul]; exact hu)
  have v := (restricted_sum (w.f-D w.f) w.S u).trans
    (mul_le_mul (by rw [norm_sub_rev]; exact w.err) hu (norm_nonneg _) hδ.le)
  simp only [val_sub,sub_mul,sum_sub_distrib,←inner_of_finite w.off] at v
  rw [w.mean_eq hD]
  have h : ⟪w.f,u⟫ - (∑ y ∈ w.S, val (D w.f) y * val u y)/(1+δ) ≤ 2*δ*M := by
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < 1+δ)]
    linarith only [v,mul_le_mul_of_nonneg_right b hδ.le,
      mul_nonneg (sq_nonneg δ) ((norm_nonneg u).trans hu)]
  linarith only [h,t]

end Window
end Interval
end Counting
end RandomWalks
