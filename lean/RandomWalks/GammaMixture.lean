import RandomWalks.GammaTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory Real ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace RandomWalks.IntegerWalk

/-! First draw a gamma variable of shape a. Use its value as the shape
of a second gamma variable. All rates are one. -/

/-- The fallback value at nonpositive arguments is on a null set for
every gamma law of positive shape. -/
private def shape (x : ℝ) := if 0 < x then x else 1

private lemma shape_pos (x : ℝ) : 0 < shape x := by
  unfold shape
  split <;> first | assumption | exact zero_lt_one

private lemma shape_measurable : Measurable shape :=
  Measurable.ite measurableSet_Ioi measurable_id' measurable_const

private lemma gamma_shape_measurable : Measurable (fun x => Gamma (shape x)) := by
  let F (x t : ℝ) := exp (-t) * t^(shape x-1)
  have h : Measurable (Function.uncurry F) :=
    measurable_snd.neg.exp.mul (measurable_snd.pow
      ((shape_measurable.comp measurable_fst).sub measurable_const))
  have hm := h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0:ℝ)))
  simp_rw [Gamma_eq_integral (shape_pos _)]
  exact hm.measurable

private lemma gamma_shape_law : Measurable (fun x => gammaMeasure (shape x) 1) := by
  have hm : Measurable (Function.uncurry (fun x => gammaPDF (shape x) 1)) := by
    unfold Function.uncurry gammaPDF gammaPDFReal
    simp only [one_rpow,one_mul]
    apply Measurable.ennreal_ofReal
    apply Measurable.ite (measurableSet_le measurable_const measurable_snd)
    · exact ((measurable_const.div (gamma_shape_measurable.comp measurable_fst)).mul
        (measurable_snd.pow ((shape_measurable.comp measurable_fst).sub measurable_const))).mul
        measurable_snd.neg.exp
    · exact measurable_const
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [gammaMeasure,withDensity_apply _ hs]
  exact hm.lintegral_prod_right

private lemma gamma_shape_ae (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, shape x = x := by
  rw [gammaMeasure,ae_withDensity_iff (gamma_pdf_measurable _)]
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  intro h
  have hp : 0 < x := lt_of_le_of_ne (le_of_not_gt fun h' => h (gammaPDF_of_neg h')) hx.symm
  exact if_pos hp

def gammaMixture (a : ℝ) : Measure ℝ :=
  (gammaMeasure a 1).bind (fun x => gammaMeasure (shape x) 1)

lemma gammaMixture_probability {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (gammaMixture a) := by
  letI := isProbabilityMeasure_gammaMeasure ha one_pos
  have he (x : ℝ) : gammaMeasure (shape x) 1 univ = 1 :=
    (isProbabilityMeasure_gammaMeasure (shape_pos x) one_pos).measure_univ
  constructor
  rw [gammaMixture,Measure.bind_apply MeasurableSet.univ gamma_shape_law.aemeasurable]
  simp [he]

lemma gammaMixture_exp_mem (a : ℝ) :
    ∀ᵐ y ∂gammaMixture a, exp (-y) ∈ Icc (0:ℝ) 1 := by
  have hm : Measurable (fun y : ℝ => exp (-y)) := by fun_prop
  have hs : MeasurableSet {y : ℝ | ¬ exp (-y) ∈ Icc (0:ℝ) 1} :=
    (measurableSet_Icc.preimage hm).compl
  rw [ae_iff,gammaMixture,Measure.bind_apply hs gamma_shape_law.aemeasurable]
  have he (x : ℝ) : gammaMeasure (shape x) 1 {y | ¬ exp (-y) ∈ Icc (0:ℝ) 1} = 0 :=
    ae_iff.mp (gamma_exp_mem _)
  simp only [he,lintegral_zero]

lemma gammaMixture_exp_top {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    0 < gammaMixture a {y | t < exp (-y) ∧ exp (-y) < 1} := by
  letI := isProbabilityMeasure_gammaMeasure ha one_pos
  have hm : Measurable (fun y : ℝ => exp (-y)) := by fun_prop
  have hs : MeasurableSet {y | t < exp (-y) ∧ exp (-y) < 1} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  rw [gammaMixture,Measure.bind_apply hs gamma_shape_law.aemeasurable]
  apply (lintegral_pos_iff_support ((Measure.measurable_coe hs).comp gamma_shape_law)).mpr
  refine lt_of_lt_of_le (show 0 < gammaMeasure a 1 univ by simp) (measure_mono ?_)
  exact fun x _ => (gamma_exp_top (shape_pos x) t ht).ne'

lemma gammaMixture_exp_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ y, exp (-y)^n ∂gammaMixture a) = (1+log (1+(n:ℝ)))^(-a) := by
  let f (y : ℝ) := exp (-y)^n
  have hm : Measurable f := by unfold f; fun_prop
  have hp (y : ℝ) : 0 ≤ f y := by unfold f; positivity
  have hi (x : ℝ) : Integrable f (gammaMeasure (shape x) 1) := by
    letI := isProbabilityMeasure_gammaMeasure (shape_pos x) one_pos
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [gamma_exp_mem (shape x)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
    exact pow_le_one₀ hy.1 hy.2
  have hI : (fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂gammaMeasure (shape x) 1)
      =ᵐ[gammaMeasure a 1] fun x => ENNReal.ofReal (exp (-(log (1+(n:ℝ))*x))) := by
    filter_upwards [gamma_shape_ae a] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal (hi x) (ae_of_all _ hp),
      show (∫ y, f y ∂gammaMeasure (shape x) 1) = _ from gamma_exp_moment (shape_pos x) n,
      hx,rpow_def_of_pos (by positivity),mul_neg]
  have hlog : 0 ≤ log (1+(n:ℝ)) := log_nonneg (by simp)
  rw [← gamma_laplace ha hlog]
  have hm' : Measurable (fun x : ℝ => exp (-(log (1+(n:ℝ))*x))) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable,
    gammaMixture,Measure.lintegral_bind gamma_shape_law.aemeasurable
      hm.ennreal_ofReal.aemeasurable,lintegral_congr_ae hI]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le)
    hm'.aestronglyMeasurable).symm

end RandomWalks.IntegerWalk
