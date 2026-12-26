import RandomWalks.CosineWalk

open MeasureTheory AddCircle Set Real
open scoped Real Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Pólya's criterion on the circle, with a stochastic kernel whose
return probabilities are the moments of the prescribed symbol. -/

lemma haar_integral (f : UnitAddCircle → ℝ) :
    (∫ t, f t ∂haarAddCircle) = ∫ x in (0:ℝ)..1, f x := by
  rw [integral_haarAddCircle, inv_one, one_smul]
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage 1 0 f).symm

private lemma coe_continuous : Continuous (fun x : ℝ => (x : UnitAddCircle)) :=
  AddCircle.continuous_mk' _

private lemma real_fourier (k : ℕ) (x : ℝ) :
    (fourier (k:ℤ) (x : UnitAddCircle)).re = cos (2*π*k*x) := by
  rw [fourier_coe_apply,← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

lemma cosineCoeff_nonneg {f : UnitAddCircle → ℝ}
    (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hf : ConvexOn ℝ (Icc 0 1) (fun x : ℝ => f x)) (k : ℤ) :
    0 ≤ cosineCoeff f k := by
  have H (n : ℕ) (hn : 0 < n) : 0 ≤ cosineCoeff f n := by
    rw [cosineCoeff,haar_integral]
    simp only [real_fourier]
    exact convex_cosine_nonneg (hc.comp coe_continuous) hf n hn
  by_cases hz : k = 0
  · rw [hz,cosineCoeff_zero]
    exact integral_nonneg hp
  have hk := H k.natAbs (Int.natAbs_pos.mpr hz)
  rw [Int.natCast_natAbs] at hk
  rcases le_total 0 k with h|h
  · rwa [abs_of_nonneg h] at hk
  · rwa [abs_of_nonpos h,cosineCoeff_neg] at hk

lemma double_norm_mem (t : UnitAddCircle) : 2*‖t‖ ∈ Icc (0:ℝ) 1 := by
  refine ⟨by positivity,?_⟩
  have h := norm_le_half_period (1:ℝ) (x := t) one_ne_zero
  rw [abs_one] at h
  linarith

lemma double_norm_coe {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2*‖(x : UnitAddCircle)‖ = min (2*x) (2*(1-x)) := by
  obtain ⟨ha,hb⟩ := hx
  rcases le_total x (1/2) with h|h
  · rw [min_eq_left (by linarith), (norm_coe_eq_abs_iff _ one_ne_zero).mpr,
      abs_of_nonneg ha]
    rw [abs_of_nonneg ha,abs_one]
    exact h
  · have he : (x : UnitAddCircle) = ((x-1:ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    rw [he,min_eq_right (by linarith),(norm_coe_eq_abs_iff _ one_ne_zero).mpr,
      abs_of_nonpos (by linarith)]
    · ring
    · rw [abs_of_nonpos (by linarith),abs_one]
      linarith

lemma convex_fold {Q : ℝ → ℝ} (ha : AntitoneOn Q (Icc 0 1))
    (hv : ConvexOn ℝ (Icc 0 1) Q) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun x => Q (2*‖(x : UnitAddCircle)‖)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha' hb' hab
  have hxy := (convex_Icc (0:ℝ) 1) hx hy ha' hb' hab
  have hx' := double_norm_mem (x : UnitAddCircle)
  have hy' := double_norm_mem (y : UnitAddCircle)
  refine le_trans (ha (hv.1 hx' hy' ha' hb' hab) (double_norm_mem _) ?_)
    (hv.2 hx' hy' ha' hb' hab)
  rw [double_norm_coe hxy,double_norm_coe hx,double_norm_coe hy]
  simp only [smul_eq_mul]
  apply le_min
  · linarith [mul_le_mul_of_nonneg_left (min_le_left (2*x) (2*(1-x))) ha',
      mul_le_mul_of_nonneg_left (min_le_left (2*y) (2*(1-y))) hb']
  · linarith [mul_le_mul_of_nonneg_left (min_le_right (2*x) (2*(1-x))) ha',
      mul_le_mul_of_nonneg_left (min_le_right (2*y) (2*(1-y))) hb']

lemma integral_fold {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Icc 0 1)) :
    (∫ t : UnitAddCircle, Q (2*‖t‖) ∂haarAddCircle) = ∫ u in (0:ℝ)..1, Q u := by
  let f (x : ℝ) := Q (2*‖(x : UnitAddCircle)‖)
  have hc : Continuous f :=
    hQ.comp_continuous (continuous_const.mul coe_continuous.norm) fun _ => double_norm_mem _
  have he (x : ℝ) : f (1-x) = f x := by
    simp only [f,AddCircle.coe_sub,AddCircle.coe_period,zero_sub,norm_neg]
  have hs : (∫ x in (0:ℝ)..1/2, f x) = ∫ x in (1:ℝ)/2..1, f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1/2) f 1
    simpa only [he,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] using h
  have hm : (∫ x in (0:ℝ)..1/2, f x) = ∫ x in (0:ℝ)..1/2, Q (2*x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    obtain ⟨hx,hx'⟩ := hx
    unfold f
    rw [double_norm_coe ⟨hx,by linarith⟩,min_eq_left (by linarith)]
  rw [haar_integral]
  change (∫ x in (0:ℝ)..1, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
    (hc.intervalIntegrable _ _),← hs,hm,← two_mul,
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_left Q,mul_zero]
  norm_num

/-- Every continuous, decreasing, convex symbol on the unit interval
with values in the unit interval and value one at zero gives the
full law of a symmetric convolution walk. -/
theorem convex_spectrum {Q : ℝ → ℝ} (hc : ContinuousOn Q (Icc 0 1))
    (ha : AntitoneOn Q (Icc 0 1)) (hv : ConvexOn ℝ (Icc 0 1) Q)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ Q u) (h0 : Q 0 = 1) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧
      (∀ (n : ℕ) (x y : ℤ), K.power n x y =
        cosineCoeff (fun t => Q (2*‖t‖) ^ n) (y-x)) ∧
      ∀ n : ℕ, K.power n 0 0 = ∫ u in (0:ℝ)..1, Q u ^ n := by
  let f (x : UnitAddCircle) := Q (2*‖x‖)
  have hf : Continuous f :=
    hc.comp_continuous (continuous_const.mul continuous_id.norm) double_norm_mem
  have hb (x : UnitAddCircle) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨hp _ (double_norm_mem x),
      (ha ⟨le_rfl,zero_le_one⟩ (double_norm_mem x) (double_norm_mem x).1).trans_eq h0⟩
  have he (x : UnitAddCircle) : f (-x) = f x := by simp only [f,norm_neg]
  have hn := cosineCoeff_nonneg hf (fun x => (hb x).1) (convex_fold ha hv)
  obtain ⟨K,hK,hpow⟩ := walk_of_cosineCoeff hf hb he hn (by simp [f,h0])
  refine ⟨K,hK,hpow,fun n => ?_⟩
  rw [hpow,sub_self,cosineCoeff_zero]
  exact integral_fold (Q := fun u => Q u ^ n) (hc.pow n)

private lemma first_chord {Q : ℝ → ℝ} (h0 : Q 0 = 1) (h1 : Q 1 < 1)
    {k : ℕ} (hk : 0 < k)
    (hstrict : 2 ≤ k → ∀ u ∈ Ioc (0:ℝ) 1, 2 * Q (u/2) < 1 + Q u) :
    2*Q (2*‖((1/(2*(k:ℝ)) : ℝ) : UnitAddCircle)‖) <
    Q (2*‖((0:ℝ) : UnitAddCircle)‖) + Q (2*‖((1/(k:ℝ) : ℝ) : UnitAddCircle)‖) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkl : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hu : 1/(k:ℝ) ≤ 1 := (div_le_one hk').mpr hkl
  have hhalf : 1/(2*(k:ℝ)) ≤ 1/2 := by
    rw [show 1/(2*(k:ℝ)) = (1/k)/2 by ring]
    exact div_le_div_of_nonneg_right hu (by norm_num)
  have hA : 1/(2*(k:ℝ)) ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hB : 1/(k:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by positivity,hu⟩
  rw [double_norm_coe hA,min_eq_left (by linarith only [hhalf]),
    double_norm_coe (left_mem_Icc.mpr zero_le_one),min_eq_left (by norm_num),mul_zero,h0,
    double_norm_coe hB,show 2*(1/(2*(k:ℝ))) = 1/k by ring]
  rcases (show 1 ≤ k from hk).eq_or_lt with h|h
  · subst k
    norm_num
    linarith only [h1,h0]
  · have h₂ : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from h)
    have hle : 1/(k:ℝ) ≤ 1/2 := by
      rw [div_le_div_iff₀ hk' (by norm_num : (0:ℝ) < 2)]
      linarith only [h₂]
    rw [min_eq_left (by linarith only [hle])]
    have hm := hstrict h (2*(1/k)) ⟨by positivity,by linarith only [hle]⟩
    rwa [show 2*(1/(k:ℝ))/2 = 1/k by ring] at hm

/-- The first frequency needs only a strict drop between the endpoints.
For higher frequencies it suffices to have strict midpoint inequalities
along the chords starting at zero. -/
lemma folded_coeff_positive {Q : ℝ → ℝ} (hc : ContinuousOn Q (Icc 0 1))
    (ha : AntitoneOn Q (Icc 0 1)) (hv : ConvexOn ℝ (Icc 0 1) Q)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ Q u) (h0 : Q 0 = 1) (h1 : Q 1 < 1)
    (k : ℕ) (hstrict : 2 ≤ k → ∀ u ∈ Ioc (0:ℝ) 1, 2 * Q (u/2) < 1 + Q u) :
    0 < cosineCoeff (fun t => Q (2*‖t‖)) k := by
  let f (x : UnitAddCircle) := Q (2*‖x‖)
  have hf : Continuous f :=
    hc.comp_continuous (continuous_const.mul continuous_id.norm) double_norm_mem
  rcases k.eq_zero_or_pos with hk|hk
  · rw [hk,Nat.cast_zero,cosineCoeff_zero,integral_fold hc]
    apply intervalIntegral.integral_pos zero_lt_one hc
    · exact fun u hu => hp u (Ioc_subset_Icc_self hu)
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by rw [h0]; exact zero_lt_one⟩
  change 0 < cosineCoeff f k
  rw [cosineCoeff,haar_integral]
  simp only [real_fourier]
  apply (convex_cosine_bounds (hc := hf.comp coe_continuous) (convex_fold ha hv) k hk).2
  exact first_chord h0 h1 hk hstrict

end RandomWalks.IntegerWalk
