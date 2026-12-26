import RandomWalks.UniformTail
import RandomWalks.ConvexQuantile
import RandomWalks.QuantileIntegral

open MeasureTheory Set
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Sampling a uniform fraction of the mixing variable divides its n-th
moment by n+1. The argument computes this directly for the decreasing
quantile, including distributions with an atom at zero. -/

lemma uniformTail_moment {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (n+1:ℝ) * (∫ t in Ioc (0:ℝ) 1, t^n * uniformTail x t) =
      x^(n+1) / ((n:ℝ)+1+1) := by
  rcases hx.1.eq_or_lt with hz|hx'
  · rw [← hz]
    simp [uniformTail]
  have hi : (∫ t in Ioc (0:ℝ) 1, t^n * uniformTail x t) =
      ∫ t in (0:ℝ)..x, (t^n - t^(n+1)/x) := by
    rw [← integral_below hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    by_cases h : t < x
    · simp only [if_pos h,uniformTail,if_pos hx',max_eq_left ht.1.le,
        max_eq_left (sub_nonneg.mpr ((div_le_one hx').mpr h.le)),pow_succ]
      ring
    · simp only [if_neg h,uniformTail_zero (not_lt.mp h),mul_zero]
  have h₁ : Continuous (fun t : ℝ => t^n) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => t^(n+1)/x) := by fun_prop
  rw [hi,intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_div,integral_pow,integral_pow,
    zero_pow (Nat.succ_ne_zero _),zero_pow (Nat.succ_ne_zero _),sub_zero,sub_zero,
    Nat.cast_succ,pow_succ x (n+1)]
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

lemma mean_uniformTail_moment (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (n+1:ℝ) * (∫ t in Ioc (0:ℝ) 1, t^n * ∫ w, uniformTail (X w) t ∂μ) =
      (∫ w, X w ^ (n+1) ∂μ) / ((n:ℝ)+1+1) := by
  let F (t : ℝ) (w : Ω) := t^n * uniformTail (X w) t
  have hf : Measurable (Function.uncurry F) :=
    (measurable_fst.pow_const n).mul (measurable_uniformTail (hX.comp measurable_snd) measurable_fst)
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Ω) : ‖F t w‖ ≤ 1 := by
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_right (pow_nonneg ht.1 _) (norm_uniformTail_le _ _)).trans
      (pow_le_one₀ ht.1 ht.2)
  have h := bounded_integral_swap (μ := μ) (F := F) hf hbound
  simp only [F,integral_const_mul] at h
  rw [h,← integral_const_mul,← integral_div]
  exact integral_congr_ae (hb.mono fun _ hw => uniformTail_moment hw n)

/-- A continuous convex decreasing quantile with prescribed moments. -/
theorem uniform_product_quantile (hX : Measurable X)
    (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (htop : ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w}) :
    ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 1) ∧ AntitoneOn Q (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) Q ∧ MapsTo Q (Icc 0 1) (Icc 0 1) ∧ Q 0 = 1 ∧
      (∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        t < Q u ↔ u < ∫ w, uniformTail (X w) t ∂μ) ∧
      ∀ n : ℕ, (∫ u in (0:ℝ)..1, Q u ^ n) = (∫ w, X w ^ n ∂μ) / ((n:ℝ)+1) := by
  have hc := uniformTail_continuous μ hX
  obtain ⟨Q,hQ,ha,hv,hm,h0,he⟩ := convex_quantile hc (uniformTail_mean_convex μ hX)
    (fun t ht => uniformTail_mean_pos hX ht.1 (htop t ht)) (uniformTail_mean_one hb)
  refine ⟨Q,hQ,ha,hv,hm,h0,he,?_⟩
  rintro (_|n)
  · simp
  · rw [quantile_moment hc (fun t _ => uniformTail_mean_mem μ hX t) hm he n,Nat.cast_succ]
    exact mean_uniformTail_moment hX hb n

end RandomWalks.IntegerWalk
