import RandomWalks.UniformMoments

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! A strict chord inequality at the upper endpoint of the spectral
interval suffices for positivity at every nonzero frequency. -/

private lemma tail_midpoint {x z : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hz : z ≤ 1) :
    2 * uniformTail z ((1+x)/2) ≤ uniformTail z x ∧
    (x < z → z < 1 → 2 * uniformTail z ((1+x)/2) < uniformTail z x) := by
  by_cases h : z ≤ (1+x)/2
  · rw [uniformTail_zero h,mul_zero]
    exact ⟨(uniformTail_mem _ _).1,fun h' _ => uniformTail_pos hx.1 h'⟩
  have hx0 := hx.1
  have hx1 := hx.2
  have hm : (1+x)/2 < z := not_le.mp h
  have hz0 : 0 < z := by linarith
  have hxz : x < z := by linarith
  simp only [uniformTail,if_pos hz0,max_eq_left hx0,
    max_eq_left (show 0 ≤ (1+x)/2 by linarith),
    max_eq_left (sub_nonneg.mpr ((div_le_one hz0).mpr hm.le)),
    max_eq_left (sub_nonneg.mpr ((div_le_one hz0).mpr hxz.le))]
  constructor
  · field_simp
    linarith
  · intro _ hz'
    field_simp
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

lemma strict_mean_tail (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (htop : 0 < μ {w | x < X w ∧ X w < 1}) :
    2 * (∫ w, uniformTail (X w) ((1+x)/2) ∂μ) < ∫ w, uniformTail (X w) x ∂μ := by
  have hi := integrable_uniformTail (μ := μ) hX
  have h₂ := (hi ((1+x)/2)).const_mul 2
  have h : 0 < ∫ w, (uniformTail (X w) x - 2 * uniformTail (X w) ((1+x)/2)) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae _ ((hi x).sub h₂)).mpr
    · exact htop.trans_le (measure_mono fun w hw =>
        (sub_pos.mpr ((tail_midpoint hx hw.2.le).2 hw.1 hw.2)).ne')
    · exact hb.mono fun w hw => sub_nonneg.mpr (tail_midpoint hx hw.2).1
  rw [integral_sub (hi x) h₂,integral_const_mul] at h
  exact sub_pos.mp h

lemma quantile_one {Q : ℝ → ℝ} (hX : Measurable X) (hm : MapsTo Q (Icc 0 1) (Icc 0 1))
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      t < Q u ↔ u < ∫ w, uniformTail (X w) t ∂μ) : Q 1 = 0 := by
  have h := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h' := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  exact le_antisymm (le_of_not_gt fun hq =>
    (uniformTail_mean_mem μ hX 0).2.not_gt ((he 1 h 0 h').mp hq)) (hm h).1

theorem quantile_strict_chord {Q : ℝ → ℝ} (hX : Measurable X)
    (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (htop : ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w ∧ X w < 1})
    (hm : MapsTo Q (Icc 0 1) (Icc 0 1)) (hv : ConvexOn ℝ (Icc 0 1) Q) (h0 : Q 0 = 1)
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      t < Q u ↔ u < ∫ w, uniformTail (X w) t ∂μ)
    (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : 2 * Q (u/2) < 1 + Q u := by
  have hu' := Ioc_subset_Icc_self hu
  have hu0 := hu.1
  have hu1 := hu.2
  have hq : Q u ∈ Ico (0:ℝ) 1 := by
    refine ⟨(hm hu').1,?_⟩
    have h := hv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hu1) hu0.le (sub_add_cancel _ _)
    rw [smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_one,h0,quantile_one hX hm he] at h
    simp only [smul_eq_mul] at h
    linarith
  let S := fun x => ∫ w, uniformTail (X w) x ∂μ
  have hqu : S (Q u) ≤ u := le_of_not_gt fun h =>
    (lt_irrefl (Q u)) ((he u hu' (Q u) (hm hu')).mpr h)
  let m := (1+Q u)/2
  have hmid : S m < u/2 := by
    have h := strict_mean_tail hX hb hq (htop _ hq)
    change 2 * S m < S (Q u) at h
    linarith
  have hm0 : 0 < m := by unfold m; linarith [hq.1]
  have hm1 : m < 1 := by unfold m; linarith [hq.2]
  have hc : Continuous S := uniformTail_continuous μ hX
  have hlo : ∀ᶠ z in 𝓝[<] m, 0 < z :=
    (eventually_gt_nhds hm0).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ z in 𝓝[<] m, S z < u/2 :=
    (hc.continuousAt.eventually (eventually_lt_nhds hmid)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hz',hz''⟩ := (hlo.and (hlt.and self_mem_nhdsWithin)).exists
  have hzm : z < m := hz''
  have hle : Q (u/2) ≤ z := by
    apply le_of_not_gt
    intro h
    exact hz'.not_ge ((he (u/2) ⟨by linarith,by linarith⟩ z
      ⟨hz.le,(hzm.trans hm1).le⟩).mp h).le
  unfold m at hzm
  linarith

end RandomWalks.IntegerWalk
