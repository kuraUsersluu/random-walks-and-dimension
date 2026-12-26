import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Integrate the region t < Q(u), equivalently u < S(t), in two orders. -/

lemma bounded_integral_swap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : ℝ → Ω → ℝ}
    (hf : Measurable (Function.uncurry F)) (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, ‖F t w‖ ≤ 1) :
    (∫ t in Ioc (0:ℝ) 1, ∫ w, F t w ∂μ) = ∫ w, (∫ t in Ioc (0:ℝ) 1, F t w) ∂μ := by
  apply integral_integral_swap
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
  have h : ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1)).prod μ, z.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  exact h.mono fun z hz => hb z.1 (Ioc_subset_Icc_self hz) z.2

lemma integral_below {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ t in Ioc (0:ℝ) 1, if t < x then f t else 0) = ∫ t in (0:ℝ)..x, f t := by
  have he : Ioc (0:ℝ) 1 ∩ Iio x = Ioo 0 x := by
    ext t
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
  change (∫ t in Ioc (0:ℝ) 1, (Iio x).indicator f t) = _
  rw [setIntegral_indicator measurableSet_Iio,he,intervalIntegral.integral_of_le hx.1,
    integral_Ioc_eq_integral_Ioo]

lemma quantile_moment {Q S : ℝ → ℝ} (hc : Continuous S)
    (hs : MapsTo S (Icc 0 1) (Icc 0 1)) (hq : MapsTo Q (Icc 0 1) (Icc 0 1))
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, t < Q u ↔ u < S t) (n : ℕ) :
    (∫ u in (0:ℝ)..1, Q u ^ (n+1)) = (n+1:ℝ) * ∫ t in Ioc (0:ℝ) 1, t^n * S t := by
  let F (t u : ℝ) := if u < S t then t^n else 0
  have hf : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd (hc.measurable.comp measurable_fst))
      (measurable_fst.pow_const n) measurable_const
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) : ‖F t u‖ ≤ 1 := by
    unfold F
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
      exact pow_le_one₀ ht.1 ht.2
    · simp
  have h₁ (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ u in Ioc (0:ℝ) 1, F t u) = t^n * S t := by
    rw [show F t = fun u => if u < S t then t^n else 0 by rfl,
      integral_below (hs (Ioc_subset_Icc_self ht)) (fun _ => t^n),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  have h₂ (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (n+1:ℝ) * (∫ t in Ioc (0:ℝ) 1, F t u) = Q u ^ (n+1) := by
    have hu' := Ioc_subset_Icc_self hu
    have h : (∫ t in Ioc (0:ℝ) 1, F t u) = ∫ t in (0:ℝ)..Q u, t^n := by
      rw [← integral_below (hq hu')]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [F,he u hu' t (Ioc_subset_Icc_self ht)]
    rw [h,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    field_simp
  have h := bounded_integral_swap (μ := volume.restrict (Ioc (0:ℝ) 1)) (F := F) hf hb
  rw [setIntegral_congr_fun measurableSet_Ioc h₁] at h
  rw [intervalIntegral.integral_of_le zero_le_one,h,← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioc h₂).symm

end RandomWalks.IntegerWalk
