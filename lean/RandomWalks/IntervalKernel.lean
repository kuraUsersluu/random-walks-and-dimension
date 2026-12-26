import RandomWalks.TiltStopping

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2

/-! The transfer from a tilted kernel to a finite auxiliary chain uses
only single-time powers and a bounded family of endpoint vectors. -/

namespace Interval
variable {U : Type*} {D : L2 U →L[ℝ] L2 U}

def H (D : L2 U →L[ℝ] L2 U) (i : ℕ) (x y : U) : ℝ :=
  HilbertKernel.entry delta (D^i) x y

lemma H_zero (x : U) : H D 0 x x = 1 := by
  classical
  rw [H,HilbertKernel.entry,pow_zero,ContinuousLinearMap.one_apply,
    orthonormal_iff_ite.mp (orthonormal U),if_pos rfl]

lemma H_one (x y : U) : H D 1 x y = HilbertKernel.entry delta D x y := by rw [H,pow_one]

lemma H_symm (hd : D.IsSymmetric) (n : ℕ) (x y : U) : H D n x y = H D n y x :=
  HilbertKernel.symm_entry hd n x y

lemma H_step (i : ℕ) (x y : U) :
    HasSum (fun z => H D 1 x z * H D i z y) (H D (i+1) x y) := by
  simp only [H,pow_succ']
  exact HilbertKernel.compose expansion _ _ _ _

lemma row (D : L2 U →L[ℝ] L2 U) (v : L2 U) (x : U) :
    HasSum (fun y => H D 1 x y * val v y) (val (D v) x) := by
  have t := (innerSL ℝ (delta x)).hasSum (D.hasSum (expansion v))
  simpa only [H_one,HilbertKernel.entry,innerSL_apply_apply,inner_delta,map_smul,
    smul_apply,mul_comm] using t

lemma row_of_finite (D : L2 U →L[ℝ] L2 U) {v : L2 U} {S : Finset U}
    (h : ∀ i ∉ S, val v i = 0) (x : U) :
    val (D v) x = ∑ y ∈ S, H D 1 x y * val v y := by
  rw [← (row D v x).tsum_eq]
  exact tsum_eq_sum (fun y hy => by rw [h y hy,mul_zero])

lemma inner_of_finite {v : L2 U} {S : Finset U}
    (h : ∀ i ∉ S, val v i = 0) (u : L2 U) :
    ⟪v,u⟫ = ∑ y ∈ S, val v y * val u y := by
  rw [inner_eq]
  exact tsum_eq_sum (fun y hy => by rw [h y hy,zero_mul])

lemma val_sub (f g : L2 U) (x : U) : val (f-g) x = val f x - val g x := rfl

lemma square_sum (v : L2 U) (S : Finset U) : ∑ i ∈ S, val v i ^ 2 ≤ ‖v‖^2 := by
  rw [L2.norm_sq]
  exact (summable_sq v).sum_le_tsum S (fun _ _ => sq_nonneg _)

lemma restricted_sum (v : L2 U) (S : Finset U) (w : L2 U) :
    (∑ i ∈ S, val v i * val w i) ≤ ‖v‖ * ‖w‖ := by
  have a := sum_mul_sq_le_sq_mul_sq S (val v) (val w)
  have b := mul_le_mul (square_sum v S) (square_sum w S)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have t := a.trans b
  rw [← mul_pow] at t
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by rw [sq_abs]; exact t))

variable (hd : ∀ x y, 0 ≤ H D 1 x y)
include hd

lemma H_nonneg (i : ℕ) (x y : U) : 0 ≤ H D i x y :=
  HilbertKernel.nonneg_pow (orthonormal U) expansion
    (fun x y => by rw [←H_one]; exact hd x y) _ _ _

lemma action_nonneg {v : L2 U} (hv : ∀ y, 0 ≤ val v y) (x : U) : 0 ≤ val (D v) x :=
  HasSum.nonneg (fun y => mul_nonneg (hd _ _) (hv y)) (row D v x)

lemma power_nonneg {v : L2 U} (hv : ∀ y, 0 ≤ val v y) (i : ℕ) (x : U) :
    0 ≤ val ((D^i) v) x := by
  induction i generalizing x with
  | zero => simpa using hv x
  | succ i ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact action_nonneg hd ih _

lemma action_mono {u v : L2 U} (hv : ∀ y, val u y ≤ val v y) (x : U) :
    val (D u) x ≤ val (D v) x := by
  have t := action_nonneg hd (v := v-u) (fun y => sub_nonneg.mpr (hv y)) x
  rw [map_sub,val_sub] at t
  exact sub_nonneg.mp t

lemma row_lower {v : L2 U} (hv : ∀ y, 0 ≤ val v y) (S : Finset U) (x : U) :
    ∑ y ∈ S, H D 1 x y * val v y ≤ val (D v) x :=
  ((row D v x).summable.sum_le_tsum S
    (fun y _ => mul_nonneg (hd _ _) (hv y))).trans_eq (row D v x).tsum_eq

lemma row_point {v : L2 U} (hv : ∀ y, 0 ≤ val v y) (x y : U) :
    H D 1 x y * val v y ≤ val (D v) x := by
  simpa only [sum_singleton] using row_lower hd hv {y} x


omit hd

open scoped Classical in
def cut (S : Finset U) (v : L2 U) : L2 U :=
  ofFun (fun x => if x ∈ S then val v x else 0)
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
      dsimp only
      split
      · exact le_rfl
      · simpa using sq_nonneg (val v i)) (summable_sq v))

lemma cut_mem {S : Finset U} (v : L2 U) {x : U} (hx : x ∈ S) :
    val (cut S v) x = val v x := by classical exact if_pos hx

lemma cut_out (S : Finset U) (v : L2 U) : ∀ x ∉ S, val (cut S v) x = 0 := by
  classical exact fun x hx => if_neg hx

lemma cut_norm (S : Finset U) (v : L2 U) :
    ‖cut S v‖^2 = ∑ i ∈ S, val v i ^ 2 := by
  rw [L2.norm_sq,tsum_eq_sum (s := S) (fun i hi => by rw [cut_out S v i hi]; norm_num)]
  exact sum_congr rfl fun i hi => by rw [cut_mem v hi]

lemma cut_le (S : Finset U) {v : L2 U} (hv : ∀ i, 0 ≤ val v i) (i : U) :
    val (cut S v) i ≤ val v i := by
  by_cases hi : i ∈ S
  · rw [cut_mem _ hi]
  · rw [cut_out _ _ _ hi]; exact hv _

lemma cut_nonneg (S : Finset U) {v : L2 U} (hv : ∀ i, 0 ≤ val v i) (i : U) :
    0 ≤ val (cut S v) i := by
  by_cases hi : i ∈ S
  · rw [cut_mem _ hi]; exact hv _
  · rw [cut_out _ _ _ hi]

lemma finite_approx (v : L2 U) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset U, ‖v - cut S v‖ ≤ ε := by
  have h (S : Finset U) : cut S v = ∑ i ∈ S, ⟪delta i,v⟫ • delta i := by
    classical
    ext x
    rw [←inner_delta,←inner_delta,inner_sum]
    simp only [real_inner_smul_right,orthonormal_iff_ite.mp (orthonormal U),mul_ite,mul_one,
      mul_zero,sum_ite_eq,inner_delta]
    rfl
  have t : Tendsto (fun S : Finset U => cut S v) atTop (𝓝 v) := by
    simp_rw [h]
    exact expansion v
  obtain ⟨S,hS⟩ := ((Metric.tendsto_nhds.mp t) ε he).exists
  rw [dist_comm,dist_eq_norm] at hS
  exact ⟨S,hS.le⟩

/-- Restrict a nonnegative approximate eigenvector to a finite set
where its pointwise upward error is relatively small. -/
lemma good_cut {v : L2 U} (hv : ∀ x, 0 ≤ val v x) {δ ε : ℝ}
    (hd₀ : 0 < δ) (he : 0 < ε) (hr : ‖D v - v‖ ≤ δ*ε) :
    ∃ S : Finset U, (∀ x ∈ S, 0 < val v x ∧ val (D v) x ≤ (1+δ)*val v x) ∧
      ‖v - cut S v‖ ≤ 2*ε := by
  classical
  obtain ⟨T,hT⟩ := finite_approx v he
  let S := T.filter fun x => 0 < val v x ∧ val (D v) x ≤ (1+δ)*val v x
  refine ⟨S,fun x hx => (mem_filter.mp hx).2,?_⟩
  have hu (x : U) : (δ*val (cut T v-cut S v) x)^2 ≤ val (D v-v) x ^ 2 := by
    rw [val_sub,val_sub]
    by_cases hx : x ∈ S
    · rw [cut_mem v (mem_filter.mp hx).1,cut_mem v hx,sub_self,mul_zero]
      simpa using sq_nonneg (val (D v) x-val v x)
    rw [cut_out _ _ _ hx]
    by_cases ht : x ∈ T
    · rw [cut_mem v ht,sub_zero]
      rcases (hv x).eq_or_lt with e | e
      · rw [←e]; simp [sq_nonneg]
      have h : (1+δ)*val v x < val (D v) x := lt_of_not_ge
        (fun ha => hx (mem_filter.mpr ⟨ht,e,ha⟩))
      exact pow_le_pow_left₀ (mul_nonneg hd₀.le (hv _)) (by linarith) 2
    · rw [cut_out _ _ _ ht,sub_zero,mul_zero]
      simpa using sq_nonneg (val (D v) x-val v x)
  have h : ‖δ • (cut T v - cut S v)‖^2 ≤ ‖D v-v‖^2 := by
    rw [L2.norm_sq,L2.norm_sq]
    exact (summable_sq _).tsum_le_tsum hu (summable_sq _)
  have g := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).trans hr
  rw [norm_smul,Real.norm_of_nonneg hd₀.le] at g
  have t := (mul_le_mul_iff_right₀ hd₀).mp g
  have w := dist_triangle v (cut T v) (cut S v)
  simp only [dist_eq_norm] at w
  linarith only [w,hT,t]

end Interval
end Counting
end RandomWalks
