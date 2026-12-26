import RandomWalks.IntervalRecord

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2 HilbertKernel ReturnTail

variable {U : Type*} {Q : L2 U →L[ℝ] L2 U} {o : U} {B : ℝ}

theorem row_constants (htr : Transitive delta Q o)
    (hr : ∀ x, HasSum (HilbertKernel.entry delta Q x) B) (hB : 1 < B) :
    ∃ s b δ₀ : ℝ, 0 < s ∧ 0 < b ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ {D : L2 U →L[ℝ] L2 U} {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        (∀ x y, HilbertKernel.entry delta Q x y ≤ H D 1 x y) →
        ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+δ)) ∧
          exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+δ) := by
  obtain ⟨s,b,hs,hb,h⟩ := large_entries (hr o) hB
  have hp : 0 < exp b - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hb)
  refine ⟨s/2,b/2,min 1 (exp b-1),by positivity,by positivity,by positivity,min_le_left _ _,?_⟩
  intro D δ hδ hδ' hd x
  obtain ⟨g,rfl,hg⟩ := htr x
  have hl : exp (2*b) ≤ ∑' y, if s ≤ HilbertKernel.entry delta Q (g o) y then
      HilbertKernel.entry delta Q (g o) y else 0 := by
    rw [← g.tsum_eq]
    simpa only [hg] using h
  obtain ⟨T,ht,hu⟩ := heavy_witness (hr (g o)).summable hs hl
  refine ⟨T,?_ ,?_⟩
  · intro y hy
    rw [le_div_iff₀ (by positivity)]
    have h1 := hδ'.trans (min_le_left _ _)
    linarith only [mul_le_mul_of_nonneg_left h1 hs.le,(ht y hy).trans (hd _ _)]
  · rw [←sum_div,le_div_iff₀ (by positivity),show 2*(b/2) = b by ring]
    have h1 : 1 + δ ≤ exp b := by linarith only [hδ'.trans (min_le_right _ _)]
    rw [two_mul,exp_add] at hu
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans
      (hu.trans (sum_le_sum fun _ _ => hd _ _))

lemma tilt_symm (hQ : Q.IsSymmetric) (o : U) (j : ℕ) :
    (tiltOp Q (delta o) j).IsSymmetric := by
  intro x y
  change ⟪tiltOp Q (delta o) j x,y⟫ = ⟪x,tiltOp Q (delta o) j y⟫
  rw [tiltOp,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_right,hQ.apply_clm]

lemma tilt_diag_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →L[ℝ] E) (u v : E) (j i : ℕ) :
    ⟪v, ((tiltOp P u j)^i) v⟫ = exp (Tilt.d (moment P u) j)^i * ⟪v, (P^i) v⟫ := by
  rw [tiltOp,smul_pow,ContinuousLinearMap.smul_apply,real_inner_smul_right]

lemma tilt_diag (htr : Transitive delta Q o) (j i : ℕ) (x : U) :
    H (tiltOp Q (delta o) j) i x x = Tilt.b (moment Q (delta o)) j i := by
  rw [H,HilbertKernel.entry,tilt_diag_aux,Tilt.b,exp_nat_mul,mul_comm _ (exp _ ^ _)]
  rw [←common_diagonal (orthonormal U) expansion htr i x]
  rfl

lemma tilt_one (o : U) (j : ℕ) (x y : U) :
    H (tiltOp Q (delta o) j) 1 x y =
      exp (Tilt.d (moment Q (delta o)) j)*HilbertKernel.entry delta Q x y := by
  rw [H_one,tiltOp,HilbertKernel.entry,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  rfl

lemma eighth_tendsto : Tendsto (fun n : ℕ => 2*(n/8)) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (8*i)] with n hn
  omega

theorem record_relative (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hq : ∀ x y, 0 ≤ HilbertKernel.entry delta Q x y) (htr : Transitive delta Q o)
    (hr : ∀ x, HasSum (HilbertKernel.entry delta Q x) B) (hB : 1 < B)
    (h : Tilt.Moments (moment Q (delta o)))
    (hs : Tendsto (Tilt.d (moment Q (delta o))) atTop (𝓝 0)) :
    let a := moment Q (delta o)
    ∀ η : ℝ, 0 < η → ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, Tilt.Record a Tilt.quad n →
      late (Tilt.b a (2*(n/8))) L (n/8) ≤ η*cumul (Tilt.b a (2*(n/8))) (n/8) := by
  intro a η he
  obtain ⟨s,b,δ₀,hsp,hb,hδ₀,hδ₁,hrows⟩ := row_constants htr hr hB
  have rp := radius_pos
  obtain ⟨L,δ,hL,hδ,hu,ht⟩ := small_relative (U := U) (by linarith : 0 ≤ 2*B)
    (by positivity : 0 < 2*(2*radius)) hb hsp he hδ₀
  obtain ⟨k,hk⟩ := exists_nat_gt (2*radius/(δ*(δ/16)))
  have t : Tendsto (fun n => exp (Tilt.d a (2*(n/8)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,exp_zero,a] using (continuous_exp.tendsto _).comp
      (hs.comp eighth_tendsto)
  refine ⟨L,hL,?_⟩
  filter_upwards [eventually_ge_atTop (8*(L+k+1)),t.eventually_lt_const
    (by norm_num : (1:ℝ) < 2)] with n hn hw hrec
  let j := 2*(n/8)
  let D := tiltOp Q (delta o) j
  have hD : ‖D‖ ≤ 2 := by
    unfold D tiltOp
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,h1,mul_one]
    exact hw.le
  have hg : 2*radius ≤ (n/8+1:ℕ)*(δ*(δ/16)) :=
    (div_le_iff₀ (by positivity)).mp (hk.le.trans (Nat.cast_le.mpr (by omega)))
  have hq' (x y : U) : 0 ≤ H Q 1 x y := by rw [H_one]; exact hq _ _
  obtain ⟨w⟩ := record_window hQ hq' h (by omega : 8 ≤ n) hrec hδ (hu.trans hδ₁) hg hD
  have hd (x y : U) : HilbertKernel.entry delta Q x y ≤ H D 1 x y := by
    rw [show D = tiltOp Q (delta o) j from rfl,tilt_one]
    exact le_mul_of_one_le_left (hq _ _) (one_le_exp_iff.mpr (Tilt.d_nonneg h _))
  refine ht (by omega) (fun i => (Tilt.b_pos h _ i).le)
    (fun i l hil hl => Tilt.b_early_mono h hil (by omega)) (tilt_symm hQ o j)
    (fun x y => (hq x y).trans (hd x y)) ?_ (tilt_diag htr j) hD ?_ (hrows hδ hu hd) w
  · intro i x y
    exact (le_abs_self _).trans
      (tilted_entry hQ hp (common_diagonal (orthonormal U) expansion htr) _ _ _ _)
  · intro x T
    simp only [tilt_one,←mul_sum]
    exact mul_le_mul hw.le ((hr x).summable.sum_le_tsum T (fun y _ => hq x y)
      |>.trans_eq (hr x).tsum_eq) (sum_nonneg fun y _ => hq x y) (by norm_num)

end Interval
end Counting
end RandomWalks
