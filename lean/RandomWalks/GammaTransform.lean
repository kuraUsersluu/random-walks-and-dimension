import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The gamma transform and the support of its exponential image. -/

lemma gamma_pdf_measurable (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal a 1).ennreal_ofReal

lemma gamma_nonnegative (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, 0 ≤ x := by
  rw [gammaMeasure,ae_withDensity_iff (gamma_pdf_measurable _)]
  exact ae_of_all _ fun x hx => le_of_not_gt fun h => hx (gammaPDF_of_neg h)

lemma gamma_exp_mem (a : ℝ) : ∀ᵐ x ∂gammaMeasure a 1, exp (-x) ∈ Icc (0:ℝ) 1 := by
  filter_upwards [gamma_nonnegative a] with x hx
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

lemma gamma_exp_top {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    0 < gammaMeasure a 1 {x | t < exp (-x) ∧ exp (-x) < 1} := by
  have hc : Continuous (fun x : ℝ => exp (-x)) := by fun_prop
  have h : t < exp (-(0:ℝ)) := by simpa using ht.2
  have he := (hc.continuousAt (x := (0:ℝ))).eventually (eventually_gt_nhds h)
  obtain ⟨b,hb,hb'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hb0 : 0 < b := hb'
  have hp : 0 < gammaMeasure a 1 (Ioo 0 b) := by
    rw [gammaMeasure,withDensity_apply _ measurableSet_Ioo,
      setLIntegral_pos_iff (gamma_pdf_measurable _)]
    refine lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) b) from
      isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr hb0)) (measure_mono ?_)
    intro x hx
    exact ⟨(ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha one_pos hx.1)).ne',hx⟩
  refine hp.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨hb.trans (exp_lt_exp.mpr (neg_lt_neg hx.2)),
    exp_lt_one_iff.mpr (neg_neg_of_pos hx.1)⟩

lemma gamma_laplace {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    (∫ x, exp (-(s*x)) ∂gammaMeasure a 1) = (1+s)^(-a) := by
  have h : 0 < 1+s := by positivity
  have he (x : ℝ) : (gammaPDF a 1 x).toReal • exp (-(s*x)) =
      (Ici (0:ℝ)).indicator
        (fun t => (1/Gamma a) * (t^(a-1) * exp (-((1+s)*t)))) x := by
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos _),smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0:ℝ) from hx),gammaPDFReal,if_pos hx,one_rpow,
        one_mul,mul_assoc,mul_assoc,← exp_add]
      ring_nf
    · rw [indicator_of_notMem (show x ∉ Ici (0:ℝ) from hx),gammaPDFReal,if_neg hx,zero_mul]
  rw [gammaMeasure,integral_withDensity_eq_integral_toReal_smul (gamma_pdf_measurable _)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi ha h,div_rpow zero_le_one h.le,one_rpow,
    rpow_neg h.le]
  have hg := Gamma_pos_of_pos ha
  field_simp

lemma gamma_exp_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ x, exp (-x)^n ∂gammaMeasure a 1) = (1+(n:ℝ))^(-a) := by
  rw [← gamma_laplace ha (Nat.cast_nonneg n)]
  simp only [← Real.exp_nat_mul,mul_neg]

end RandomWalks.IntegerWalk
