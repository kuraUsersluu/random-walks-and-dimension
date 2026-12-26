import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section

namespace RandomWalks.IntegerWalk

/-! For a mixing variable X in the unit interval, the survival function
of the product with an independent uniform variable is the average of
these truncated affine functions. We include X = 0. -/

def uniformTail (x t : ℝ) : ℝ :=
  if 0 < x then max (1 - max t 0 / x) 0 else 0

lemma uniformTail_mem (x t : ℝ) : uniformTail x t ∈ Icc (0:ℝ) 1 := by
  by_cases h : 0 < x
  · rw [uniformTail,if_pos h]
    exact ⟨le_max_right _ _,max_le
      (sub_le_self _ (div_nonneg (le_max_right _ _) h.le)) zero_le_one⟩
  · rw [uniformTail,if_neg h]
    exact left_mem_Icc.mpr zero_le_one

lemma norm_uniformTail_le (x t : ℝ) : ‖uniformTail x t‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (uniformTail_mem x t).1]
  exact (uniformTail_mem x t).2

lemma uniformTail_zero {x t : ℝ} (h : x ≤ t) : uniformTail x t = 0 := by
  by_cases hx : 0 < x
  · rw [uniformTail,if_pos hx]
    exact max_eq_right (sub_nonpos.mpr ((one_le_div hx).mpr (h.trans (le_max_left _ _))))
  · exact if_neg hx

lemma uniformTail_pos {x t : ℝ} (ht : 0 ≤ t) (h : t < x) : 0 < uniformTail x t := by
  have hx := ht.trans_lt h
  rw [uniformTail,if_pos hx,max_eq_left ht]
  exact (sub_pos.mpr ((div_lt_one hx).mpr h)).trans_le (le_max_left _ _)

lemma uniformTail_convex (x : ℝ) : ConvexOn ℝ (Icc 0 1) (uniformTail x) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a b ha hb hab
  have hu := (convex_Icc (0:ℝ) 1) hs ht ha hb hab
  simp only [smul_eq_mul] at hu
  by_cases hx : 0 < x
  · simp only [uniformTail,if_pos hx,max_eq_left hu.1,max_eq_left hs.1,max_eq_left ht.1,
      smul_eq_mul]
    apply max_le
    · calc
        _ = a*(1-s/x) + b*(1-t/x) := by
          rw [add_div]
          ring_nf
          linarith
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  · simp [uniformTail,hx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

lemma measurable_uniformTail {t : Ω → ℝ} (hX : Measurable X) (ht : Measurable t) :
    Measurable (fun w => uniformTail (X w) (t w)) := by
  unfold uniformTail
  exact Measurable.ite (measurableSet_lt measurable_const hX)
    ((measurable_const.sub ((ht.max measurable_const).div hX)).max measurable_const)
    measurable_const

variable [IsProbabilityMeasure μ]

lemma integrable_uniformTail (hX : Measurable X) (t : ℝ) :
    Integrable (fun w => uniformTail (X w) t) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_uniformTail hX measurable_const).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_uniformTail_le _ _)

lemma uniformTail_continuous (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    Continuous (fun t => ∫ w, uniformTail (X w) t ∂μ) := by
  apply continuous_of_dominated (bound := fun _ => (1:ℝ))
  · exact fun t => (measurable_uniformTail hX measurable_const).aestronglyMeasurable
  · exact fun t => ae_of_all _ fun w => norm_uniformTail_le _ _
  · exact integrable_const _
  · refine ae_of_all _ fun w => ?_
    by_cases h : 0 < X w
    · simp only [uniformTail,if_pos h]
      fun_prop
    · simp only [uniformTail,if_neg h]
      exact continuous_const

lemma uniformTail_mean_convex (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) :
    ConvexOn ℝ (Icc 0 1) (fun t => ∫ w, uniformTail (X w) t ∂μ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a b ha hb hab
  have hi := integrable_uniformTail (μ := μ) hX
  have hm := integral_mono (hi (a • s + b • t))
    (((hi s).const_mul a).add ((hi t).const_mul b))
    (fun w => (uniformTail_convex (X w)).2 hs ht ha hb hab)
  simpa only [Pi.add_apply,integral_add ((hi s).const_mul a) ((hi t).const_mul b),
    integral_const_mul,smul_eq_mul] using hm

lemma uniformTail_mean_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable X) (t : ℝ) :
    (∫ w, uniformTail (X w) t ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun w => (uniformTail_mem (X w) t).1),?_⟩
  have h := integral_mono (integrable_uniformTail (μ := μ) hX t) (integrable_const (1:ℝ))
    (fun w => (uniformTail_mem (X w) t).2)
  simpa using h

lemma uniformTail_mean_pos (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t)
    (h : 0 < μ {w | t < X w}) : 0 < ∫ w, uniformTail (X w) t ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun w => (uniformTail_mem (X w) t).1)
    (integrable_uniformTail hX t)]
  exact h.trans_le (measure_mono fun _ h' => (uniformTail_pos ht h').ne')

omit [IsProbabilityMeasure μ] in
lemma uniformTail_mean_one (hX : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1) :
    (∫ w, uniformTail (X w) 1 ∂μ) = 0 := by
  have h : (fun w => uniformTail (X w) 1) =ᵐ[μ] fun _ => 0 :=
    hX.mono (fun w hw => uniformTail_zero hw.2)
  rw [integral_congr_ae h,integral_zero]

end RandomWalks.IntegerWalk
