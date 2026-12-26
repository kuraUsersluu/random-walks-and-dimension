import RandomWalks.ConvexSpectrum

open MeasureTheory Real Set AddCircle
open scoped Real
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The circle criterion with angles in radians and two-sided Fourier
coefficients. Strict convexity is needed only near the origin. -/

def circleStep (Q : ℝ → ℝ) (k : ℤ) : ℝ :=
  ∫ u in (0:ℝ)..1, Q u * cos (π*k*u)

private lemma cosine_distance (k : ℤ) (t : UnitAddCircle) :
    (fourier k t).re = cos (π*k*(2*‖t‖)) := by
  have h : t ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (-(1/2)) (-(1/2)+1) := by
    rw [coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨x,⟨ha,hb⟩,rfl⟩ := h
  have hx : |x| ≤ |(1:ℝ)|/2 := by
    rw [abs_one,abs_le]
    exact ⟨ha,by linarith⟩
  have he : (fourier k (x : UnitAddCircle)).re = cos (π*k*(2*x)) := by
    rw [fourier_coe_apply,← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [he,(norm_coe_eq_abs_iff _ one_ne_zero).mpr hx]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,mul_neg,cos_neg]

lemma circleStep_eq {Q : ℝ → ℝ} (hc : ContinuousOn Q (Icc 0 1)) (k : ℤ) :
    circleStep Q k = cosineCoeff (fun t => Q (2*‖t‖)) k := by
  rw [circleStep,← integral_fold (Q := fun u => Q u * cos (π*k*u))
    (hc.mul (by fun_prop)),cosineCoeff]
  simp only [cosine_distance,mul_comm]

private lemma strict_chord {Q : ℝ → ℝ} (hv : ConvexOn ℝ (Icc 0 1) Q)
    (h0 : Q 0 = 1) {a : ℝ} (ha : 0 < a) (hs : StrictConvexOn ℝ (Ioo 0 a) Q)
    (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    2 * Q (u/2) < 1 + Q u := by
  let m := (Q u-1)/u
  let g := Q - (fun t => m*t)
  have hl (s : Set ℝ) (h : Convex ℝ s) : ConcaveOn ℝ s (fun t => m*t) := by
    refine ⟨h,?_⟩
    intro x _ y _ a b _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hg : ConvexOn ℝ (Icc 0 1) g := hv.sub (hl _ hv.1)
  have hg' : StrictConvexOn ℝ (Ioo 0 a) g := hs.sub_concaveOn (hl _ hs.1)
  have hgu : g u = 1 := by
    simp only [g,Pi.sub_apply,m,div_mul_cancel₀ _ hu.1.ne']
    ring
  have hb (v : ℝ) (hv' : v ∈ Icc 0 u) : g v ≤ 1 := by
    have h := hg.le_on_segment (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hu)
      (z := v) (by rw [segment_eq_Icc hu.1.le]; exact hv')
    have hg0 : g 0 = 1 := by simp [g,h0]
    rwa [hg0,hgu,max_self] at h
  have hu0 := hu.1
  obtain ⟨y,hy0,hy⟩ := exists_between (lt_min ha (half_pos hu0))
  obtain ⟨x,hx0,hx⟩ := exists_between hy0
  obtain ⟨z,hxz,hzy⟩ := exists_between hx
  have hya := (lt_min_iff.mp hy).1
  have hyu := (lt_min_iff.mp hy).2
  have hz : g z < 1 := by
    have h := hg'.lt_on_openSegment ⟨hx0,hx.trans hya⟩ ⟨hy0,hya⟩ hx.ne
      (z := z) (by rw [openSegment_eq_Ioo hx]; exact ⟨hxz,hzy⟩)
    exact h.trans_le (max_le (hb x ⟨hx0.le,by linarith⟩) (hb y ⟨hy0.le,by linarith⟩))
  have hmid : g (u/2) < 1 := by
    by_contra! h
    have hzu : z < u := by linarith
    have h' := hg.lt_right_of_left_lt ⟨(hx0.trans hxz).le,hzu.le.trans hu.2⟩
      (Ioc_subset_Icc_self hu) (z := u/2)
      (by rw [openSegment_eq_Ioo hzu]; exact ⟨by linarith,by linarith⟩) (hz.trans_le h)
    exact (h'.trans_eq hgu).not_ge h
  have hm : m*(u/2) = (Q u-1)/2 := by
    rw [← mul_div_assoc,show m*u = Q u-1 from div_mul_cancel₀ _ hu0.ne']
  change Q (u/2) - m*(u/2) < 1 at hmid
  rw [hm] at hmid
  linarith

private lemma radians_norm {t : ℝ} (ht : t ∈ Icc (-π) π) :
    2*‖((t/(2*π):ℝ) : UnitAddCircle)‖ = |t|/π := by
  have h : |t/(2*π)| ≤ |(1:ℝ)|/2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*π),abs_one,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_le.mpr ht]
  rw [(norm_coe_eq_abs_iff _ one_ne_zero).mpr h,abs_div,
    abs_of_pos (by positivity : 0 < 2*π)]
  ring

private lemma radians_fourier (k : ℤ) (t : ℝ) :
    fourier k ((t/(2*π):ℝ) : UnitAddCircle) =
      Complex.exp (Complex.I * k * t) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem circle_law {Q : ℝ → ℝ} (hc : ContinuousOn Q (Icc 0 1))
    (ha : AntitoneOn Q (Icc 0 1)) (hv : ConvexOn ℝ (Icc 0 1) Q)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ Q u) (h0 : Q 0 = 1) :
    (∀ k, 0 ≤ circleStep Q k) ∧ (∀ k, circleStep Q (-k) = circleStep Q k) ∧
      HasSum (circleStep Q) 1 ∧
      (∀ t ∈ Icc (-π) π, HasSum
        (fun k => (circleStep Q k : ℂ) * Complex.exp (Complex.I * k * t)) (Q (|t|/π) : ℂ)) ∧
      0 < circleStep Q 0 ∧
      ((∃ u ∈ Icc (0:ℝ) 1, Q u ≠ 1) → 0 < circleStep Q 1) ∧
      ((∃ a : ℝ, 0 < a ∧ StrictConvexOn ℝ (Ioo 0 a) Q) → ∀ k, 0 < circleStep Q k) := by
  let f (x : UnitAddCircle) := Q (2*‖x‖)
  have hf : Continuous f :=
    hc.comp_continuous (continuous_const.mul continuous_id.norm) double_norm_mem
  have hb (x : UnitAddCircle) : f x ≤ 1 :=
    (ha ⟨le_rfl,zero_le_one⟩ (double_norm_mem x) (double_norm_mem x).1).trans_eq h0
  have he (x : UnitAddCircle) : f (-x) = f x := by simp only [f,norm_neg]
  have hn := cosineCoeff_nonneg hf (fun x => hp _ (double_norm_mem x)) (convex_fold ha hv)
  have hw : circleStep Q = cosineCoeff f := funext (circleStep_eq hc)
  rw [hw]
  refine ⟨hn,cosineCoeff_neg f,cosineCoeff_mass hf hb he hn (by simp [f,h0]),?_,?_,?_,?_⟩
  · intro t ht
    have h := cosineCoeff_fourier hf hb he hn ((t/(2*π):ℝ) : UnitAddCircle)
    simpa only [f,radians_fourier,radians_norm ht] using h
  · rw [cosineCoeff_zero]
    unfold f
    rw [integral_fold hc]
    exact intervalIntegral.integral_pos zero_lt_one hc
      (fun _ hu => hp _ (Ioc_subset_Icc_self hu))
      ⟨0,left_mem_Icc.mpr zero_le_one,by rw [h0]; exact zero_lt_one⟩
  · rintro ⟨u,hu,h⟩
    have hu' : Q u ≤ 1 := (ha (left_mem_Icc.mpr zero_le_one) hu hu.1).trans_eq h0
    have h1 : Q 1 < 1 := (ha hu (right_mem_Icc.mpr zero_le_one) hu.2).trans_lt (hu'.lt_of_ne h)
    exact folded_coeff_positive hc ha hv hp h0 h1 1 (by omega)
  · rintro ⟨a,hpos,hs⟩ k
    have hm := strict_chord hv h0 hpos hs
    have h1 : Q 1 < 1 := by
      have h := ha (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
        (right_mem_Icc.mpr zero_le_one) (by norm_num)
      linarith only [h,hm 1 ⟨zero_lt_one,le_rfl⟩]
    have h := folded_coeff_positive hc ha hv hp h0 h1 k.natAbs (fun _ => hm)
    rw [Int.natCast_natAbs] at h
    rcases le_total 0 k with hk|hk
    · rwa [abs_of_nonneg hk] at h
    · rwa [abs_of_nonpos hk,cosineCoeff_neg] at h

end RandomWalks.IntegerWalk
