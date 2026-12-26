import RandomWalks.HausdorffWalk

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Interpolation takes place in the distribution of the spectral
variable. A point mass at c contributes c^n/(n+1) to the return law. -/

def atomReturn (c : ℝ) (n : ℕ) : ℝ := c^n / ((n:ℝ)+1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c r : ℝ}

private lemma integrable_pow (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun w => X w ^ n) μ := by
  refine (integrable_const (1:ℝ)).mono' (hX.pow_const n).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hw.1 _)]
  exact pow_le_one₀ hw.1 hw.2

lemma atomReturn_bound (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Ico (0:ℝ) 1) (htop : 0 < μ {w | c < X w ∧ X w < 1}) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, atomReturn c n ≤ C * ((∫ w, X w ^ n ∂μ) / ((n:ℝ)+1)) := by
  let A := {w | c < X w ∧ X w < 1}
  have hm : MeasurableSet A :=
    (measurableSet_lt measurable_const hX).inter (measurableSet_lt hX measurable_const)
  have hp : 0 < μ.real A := ENNReal.toReal_pos htop.ne' (measure_ne_top _ _)
  refine ⟨(μ.real A)⁻¹,inv_pos.mpr hp,fun n => ?_⟩
  rw [le_inv_mul_iff₀ hp,atomReturn,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← smul_eq_mul,← integral_indicator_const _ hm]
  refine integral_mono_ae ((integrable_const _).indicator hm) (integrable_pow hX hb n) ?_
  filter_upwards [hb] with w hw
  by_cases h : w ∈ A
  · rw [indicator_of_mem h]
    exact pow_le_pow_left₀ hc.1 h.1.le _
  · rw [indicator_of_notMem h]
    exact pow_nonneg hw.1 _

theorem insert_atom (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (htop : ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w ∧ X w < 1})
    (hr : r ∈ Ioc (0:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ (∀ k, 0 < K.q 0 k) ∧
      ∀ n : ℕ, K.power n 0 0 =
        r * ((∫ w, X w ^ n ∂μ) / ((n:ℝ)+1)) + (1-r) * atomReturn c n := by
  let ν := μ.map X
  let ρ := ENNReal.ofReal r • ν + ENNReal.ofReal (1-r) • Measure.dirac c
  have hr' := sub_nonneg.mpr hr.2
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1 :=
    (ae_map_iff hX.aemeasurable measurableSet_Icc).mpr hb
  have hδ : ∀ᵐ x ∂Measure.dirac c, x ∈ Icc (0:ℝ) 1 := by
    simp [hc.1,hc.2.le]
  letI : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add hr.1.le hr',add_sub_cancel,ENNReal.ofReal_one]
  have hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0:ℝ) 1 := by
    rw [ae_iff]
    simp only [ρ,Measure.add_apply,Measure.smul_apply,ae_iff.mp hν,ae_iff.mp hδ,smul_zero,
      add_zero]
  have hρtop (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < ρ {x | t < x ∧ x < 1} := by
    have hνt : 0 < ν (Ioo t 1) := by
      unfold ν
      rw [Measure.map_apply hX measurableSet_Ioo]
      exact htop t ht
    change 0 < ρ (Ioo t 1)
    rw [show ρ = _ + _ from rfl,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr.1).ne' hνt.ne').trans_le
      le_self_add
  obtain ⟨K,hK,_,hfull,he⟩ := hausdorff_walk (μ := ρ) (X := fun x => x)
    measurable_id' hρ (fun t ht => (hρtop t ht).trans_le (measure_mono fun _ hw => hw.1))
  refine ⟨K,hK,hfull hρtop,fun n => ?_⟩
  have hi := (integrable_pow measurable_id' hν n).smul_measure (ENNReal.ofReal_ne_top (r := r))
  have hj := (integrable_pow measurable_id' hδ n).smul_measure
    (ENNReal.ofReal_ne_top (r := 1-r))
  rw [he]
  unfold ρ ν at *
  rw [integral_add_measure hi hj,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hr.1.le,ENNReal.toReal_ofReal hr',integral_dirac,
    integral_map hX.aemeasurable (measurable_id'.pow_const n).aestronglyMeasurable,
    smul_eq_mul,smul_eq_mul,atomReturn]
  ring

end RandomWalks.IntegerWalk
