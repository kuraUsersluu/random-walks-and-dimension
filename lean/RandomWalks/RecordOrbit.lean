import RandomWalks.RecordRate

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {χ γ R t ε : ℝ}

def orbit (D : L2 U →L[ℝ] L2 U) (f : L2 U) (N i j : ℕ) :=
  (N:ℝ)⁻¹ • ∑ l ∈ Ico i j, (D^l) f

lemma orbit_at (f : L2 U) (N i j : ℕ) (x : U) :
    val (orbit D f N i j) x = (N:ℝ)⁻¹ * ∑ l ∈ Ico i j, val ((D^l) f) x := by
  rw [orbit,smul_apply,val_sum]

lemma orbit_shift (f : L2 U) (N i j k : ℕ) :
    (D^k) (orbit D f N i j) = orbit D f N (i+k) (j+k) := by
  simp only [orbit,map_smul,map_sum,←ContinuousLinearMap.mul_apply,←pow_add]
  rw [sum_Ico_add (fun l => (D^l) f)]

lemma orbit_error {f : L2 U} (hv : ∀ i ≤ 3*N, ‖(D^i) f‖ ≤ R)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ 3*N) :
    ‖D (orbit D f N i j) - orbit D f N i j‖ ≤ (N:ℝ)⁻¹*(2*R) := by
  have t : D (∑ l ∈ Ico i j, (D^l) f) - (∑ l ∈ Ico i j, (D^l) f) =
      (D^j) f - (D^i) f := by
    rw [map_sum,←sum_sub_distrib,←sum_Ico_sub (fun l => (D^l) f) hi]
    simp only [pow_succ' D,ContinuousLinearMap.mul_apply]
  rw [orbit,map_smul,←smul_sub,t,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  exact (add_le_add (hv _ hj) (hv _ (hi.trans hj))).trans_eq (two_mul R).symm

theorem orbit_clip (hd : ∀ x y, 0 ≤ H D 1 x y)
    (hχ : 0 < χ) (hN : 0 < N) (hε : 0 < ε) (hc : ε*(3*R) ≤ γ/2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (he : (1+ε)*(2*R) ≤ N*(t/2)) (he' : (1+ε)*(2*R) ≤ N*(χ*(t/4)))
    (f : L2 U) (hf : ∀ x, 0 ≤ val f x)
    (hf' : ‖f‖ = 1) (hu : ∀ i, 1 ≤ ⟪f,(D^i) f⟫)
    (hv : ∀ i ≤ 3*N, ‖(D^i) f‖ ≤ R) :
    Nonempty (Clip D N t ε⁻¹ χ γ) := by
  let g := orbit D f N N (2*N)
  let v := orbit D f N 0 (3*N)
  let F := orbit D f N 0 (2*N)
  let u := g + ε • v
  have np : 0 < (N:ℝ) := by positivity
  have p (i j : ℕ) (x : U) : 0 ≤ val (orbit D f N i j) x := by
    rw [orbit_at]
    exact mul_nonneg (by positivity) (sum_nonneg fun l _ => power_nonneg hd hf l x)
  have vg (x : U) : val g x ≤ val u x :=
    le_add_of_nonneg_right (mul_nonneg hε.le (p _ _ _))
  have hnorm : 1 ≤ ‖u‖ := by
    have t := sum_le_sum (s := Ico N (2*N)) (fun i _ => hu i)
    rw [sum_const,Nat.card_Ico,show 2*N-N = N by omega,nsmul_eq_mul,mul_one] at t
    have w : 1 ≤ ⟪f,g⟫ := by
      unfold g orbit
      rw [real_inner_smul_right,inner_sum]
      exact (one_le_inv_mul₀ np).mpr t
    have q : 0 ≤ ⟪f,v⟫ := tsum_nonneg fun x => mul_nonneg (hf x) (p _ _ _)
    have r := real_inner_le_norm f u
    rw [hf',one_mul] at r
    apply le_trans _ r
    unfold u
    rw [inner_add_right,real_inner_smul_right]
    exact w.trans (le_add_of_nonneg_right (mul_nonneg hε.le q))
  have herr : ‖D u-u‖ ≤ (N:ℝ)⁻¹*((1+ε)*(2*R)) := by
    have a : ‖D g-g‖ ≤ (N:ℝ)⁻¹*(2*R) := orbit_error hv (by omega) (by omega)
    have b : ‖D v-v‖ ≤ (N:ℝ)⁻¹*(2*R) := orbit_error hv (by omega) le_rfl
    have e : D u - u = (D g-g) + ε • (D v-v) := by
      unfold u
      rw [map_add,map_smul,smul_sub]
      abel
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (add_le_add a (mul_le_mul_of_nonneg_left b hε.le)).trans_eq (by ring)
  refine make_clip hχ ht ht' u g F (fun x => (p N (2*N) x).trans (vg x)) (p N (2*N))
    (p 0 (2*N)) hnorm (herr.trans ((inv_mul_le_iff₀ np).mpr he))
    (herr.trans ((inv_mul_le_iff₀ np).mpr he')) ?_ vg ?_ ?_
  · unfold u
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hε.le]
    apply le_trans _ hc
    apply mul_le_mul_of_nonneg_left _ hε.le
    unfold v orbit
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ np]
    apply (norm_sum_le _ _).trans
    have t0 := sum_le_sum (s := Ico 0 (3*N))
      (fun i hi => hv i (mem_Ico.mp hi).2.le)
    rw [sum_const,Nat.card_Ico,tsub_zero,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at t0
    exact t0.trans_eq (by ring)
  · intro i hi x
    unfold g F
    rw [orbit_shift,orbit_at,orbit_at]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => power_nonneg hd hf l x)
    intro l hl
    rw [mem_Ico] at hl ⊢
    omega
  · intro i hi x
    rw [le_inv_mul_iff₀ hε]
    apply le_trans _ (show ε*val v x ≤ val u x from le_add_of_nonneg_left (p _ _ _))
    apply mul_le_mul_of_nonneg_left _ hε.le
    unfold v F
    rw [orbit_shift,orbit_at,orbit_at]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => power_nonneg hd hf l x)
    intro l hl
    rw [mem_Ico] at hl ⊢
    omega

open HilbertKernel

theorem column_clip {Q : L2 U →L[ℝ] L2 U} {o : U} {n : ℕ}
    (hQ : Q.IsSymmetric) (hq : ∀ x y, 0 ≤ H Q 1 x y)
    (h : Tilt.Moments (moment Q (delta o))) (hn : 8 ≤ n)
    (hr : Tilt.Record (moment Q (delta o)) Tilt.quad n)
    (hχ : 0 < χ) (hε : 0 < ε) (hc : ε*(3*radius) ≤ γ/2)
    (ht : 0 < t) (ht' : t ≤ 1)
    (he : (1+ε)*(2*radius) ≤ (n/8:ℕ)*(t/2))
    (he' : (1+ε)*(2*radius) ≤ (n/8:ℕ)*(χ*(t/4))) :
    Nonempty (Clip (tiltOp Q (delta o) (2*(n/8))) (n/8) t ε⁻¹ χ γ) := by
  let a := moment Q (delta o)
  let N := n/8
  let D := tiltOp Q (delta o) (2*N)
  have hd (x y : U) : 0 ≤ H D 1 x y := by
    rw [H_one,show D = exp (Tilt.d a (2*N)) • Q from rfl,HilbertKernel.entry,
      ContinuousLinearMap.smul_apply,real_inner_smul_right]
    exact mul_nonneg (exp_pos _).le (by simpa only [H_one,HilbertKernel.entry] using hq x y)
  apply orbit_clip hd hχ (by omega) hε hc ht ht' he he' (column Q (delta o) N)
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

theorem eventually_clip {Q : L2 U →L[ℝ] L2 U} {o : U} {s : ℝ}
    (hQ : Q.IsSymmetric) (hq : ∀ x y, 0 ≤ H Q 1 x y)
    (h : Tilt.Moments (moment Q (delta o))) (hs : 0 < s)
    (hχ : 0 < χ) (hχ' : χ ≤ 1) (hγ : 0 < γ) :
    ∃ A M : ℝ, 0 < A ∧ ∀ᶠ n in atTop, Tilt.Record (moment Q (delta o)) Tilt.quad n →
      ∃ t : ℝ, 8*t ≤ s^2 ∧ (n/8+1:ℕ)*(6*t) ≤ M ∧
        Nonempty (Clip (tiltOp Q (delta o) (2*(n/8))) (n/8) t A χ γ) := by
  let ε := γ/(6*radius)
  have rp := radius_pos
  have hε : 0 < ε := by unfold ε; positivity
  have hc : ε*(3*radius) ≤ γ/2 := by unfold ε; field_simp; linarith
  let C := 4*((1+ε)*(2*radius))/χ
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (C + 8*C/s^2)
  refine ⟨ε⁻¹,12*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8*(k+1))] with n hn hr
  let N := n/8
  let t := C/(N:ℝ)
  have np : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have np' : 0 < (N:ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hu : C + 8*C/s^2 ≤ N := hk.le.trans (Nat.cast_le.mpr (by omega))
  have ht' : t ≤ 1 := (div_le_one np').mpr
    ((le_add_of_nonneg_right (by positivity : 0 ≤ 8*C/s^2)).trans hu)
  have e : (N:ℝ)*t = C := mul_div_cancel₀ _ np'.ne'
  have he' : (1+ε)*(2*radius) ≤ (N:ℝ)*(χ*(t/4)) := by
    have h0 : C*χ = 4*((1+ε)*(2*radius)) := div_mul_cancel₀ _ hχ.ne'
    linarith only [h0,congrArg (fun z => z*χ) e]
  have he : (1+ε)*(2*radius) ≤ (N:ℝ)*(t/2) :=
    he'.trans (mul_le_mul_of_nonneg_left
      (by linarith only [mul_le_mul_of_nonneg_right hχ' ht.le,ht]) np'.le)
  refine ⟨t,?_,?_,column_clip hQ hq h (by omega) hr hχ hε hc ht ht' he he'⟩
  · have z := (div_le_iff₀ (by positivity : 0 < s^2)).mp
      ((le_add_of_nonneg_left cp.le).trans hu)
    unfold t
    rw [←mul_div_assoc,div_le_iff₀ np',mul_comm (s^2)]
    exact z
  · change ((N+1:ℕ):ℝ)*(6*t) ≤ _
    rw [Nat.cast_succ]
    linarith only [e,mul_le_mul_of_nonneg_right np ht.le]

end Interval
end Counting
end RandomWalks
