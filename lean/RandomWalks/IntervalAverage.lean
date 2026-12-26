import RandomWalks.IntervalSmall

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {δ R : ℝ}

lemma val_sum (f : ℕ → L2 U) (T : Finset ℕ) (x : U) :
    val (∑ i ∈ T, f i) x = ∑ i ∈ T, val (f i) x := by
  simp_rw [← inner_delta,inner_sum]

theorem orbit_window (hd : ∀ x y, 0 ≤ H D 1 x y) (hn : ‖D‖ ≤ 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hN : 0 < N)
    (he : 2*R ≤ (N+1:ℕ)*(δ*(δ/16))) (f : L2 U) (hf : ∀ x, 0 ≤ val f x)
    (ht : ‖f‖ = 1) (hu : ∀ i, 1 ≤ ⟪f,(D^i) f⟫)
    (hv : ∀ i ≤ 3*N, ‖(D^i) f‖ ≤ R) : Nonempty (Window D N δ (2*(2*R))) := by
  let V := fun i : ℕ => (D^i) f
  let a := ((N+1:ℕ) : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hV (i : ℕ) (x : U) : 0 ≤ val (V i) x := power_nonneg hd hf _ _
  have hw (j : ℕ) (T : Finset ℕ) : (D^j) (∑ i ∈ T, V i) = ∑ i ∈ T, V (j+i) := by
    simp only [V,map_sum,pow_add,ContinuousLinearMap.mul_apply]
  apply make_window hd hn hδ hδ' (a • ∑ i ∈ Ico N (2*N+1), V i)
    (a • ∑ i ∈ Ico 0 (2*N+1), V i)
  · intro x
    rw [smul_apply,val_sum]
    exact mul_nonneg ha.le (sum_nonneg fun _ _ => hV _ _)
  · intro x
    rw [smul_apply,val_sum]
    exact mul_nonneg ha.le (sum_nonneg fun _ _ => hV _ _)
  · have t := sum_le_sum (s := Ico N (2*N+1)) (fun i _ => hu i)
    rw [sum_const,Nat.card_Ico,show 2*N+1-N = N+1 by omega,nsmul_eq_mul,mul_one] at t
    apply le_trans _ (show ⟪f, a • ∑ i ∈ Ico N (2*N+1), V i⟫ ≤
        ‖a • ∑ i ∈ Ico N (2*N+1), V i‖ by
      simpa only [ht,one_mul] using real_inner_le_norm f (a • ∑ i ∈ Ico N (2*N+1), V i))
    rw [real_inner_smul_right,inner_sum]
    exact (one_le_inv_mul₀ (by positivity : 0 < ((N+1:ℕ) : ℝ))).mpr t
  · have t : D (∑ i ∈ Ico N (2*N+1), V i) - (∑ i ∈ Ico N (2*N+1), V i) =
        V (2*N+1) - V N := by
      rw [map_sum,←sum_sub_distrib,←sum_Ico_sub V (by omega : N ≤ 2*N+1)]
      simp only [V,pow_succ',ContinuousLinearMap.mul_apply]
    rw [map_smul,←smul_sub,t,norm_smul,Real.norm_of_nonneg ha.le]
    have u : ‖V (2*N+1) - V N‖ ≤ 2*R :=
      (norm_sub_le _ _).trans ((add_le_add (hv (2*N+1) (by omega)) (hv N (by omega))).trans_eq
        (two_mul R).symm)
    exact (inv_mul_le_iff₀ (by positivity : 0 < ((N+1:ℕ) : ℝ))).mpr (u.trans he)
  · intro j hj x
    rw [map_smul,hw,sum_Ico_add V,smul_apply,smul_apply,val_sum,val_sum]
    apply mul_le_mul_of_nonneg_left _ ha.le
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hV _ _)
    intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro j hj
    rw [map_smul,hw,norm_smul,Real.norm_of_nonneg ha.le]
    apply (inv_mul_le_iff₀ (by positivity : 0 < ((N+1:ℕ) : ℝ))).mpr
    apply (norm_sum_le _ _).trans
    have t := sum_le_sum (s := Ico 0 (2*N+1)) (fun i hi =>
      hv (j+i) (by have := (mem_Ico.mp hi).2; omega))
    rw [sum_const,Nat.card_Ico,tsub_zero,nsmul_eq_mul] at t
    apply t.trans
    push_cast
    linarith only [hR]

end Interval
end Counting
end RandomWalks
