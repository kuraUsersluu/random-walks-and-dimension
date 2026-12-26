import RandomWalks.ConvexSpectrum
import RandomWalks.StrictQuantile
import RandomWalks.GammaTransform

open MeasureTheory Real ProbabilityTheory Set
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Realization of exact return sequences for symmetric convolution
on the integers. The kernel powers start at time zero. -/

lemma power_one (K : Counting.Kernel ℤ) (x y : ℤ) : K.power 1 x y = K.q x y := by
  rw [show 1 = (0:ℕ)+1 by rfl,Counting.Kernel.power]
  simp only [Counting.Kernel.power,mul_ite,mul_one,mul_zero,tsum_ite_eq]

theorem hausdorff_walk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (htop : ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w}) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ 0 < K.q 0 1 ∧
      ((∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w ∧ X w < 1}) → ∀ k, 0 < K.q 0 k) ∧
      ∀ n : ℕ, K.power n 0 0 = (∫ w, X w ^ n ∂μ) / ((n:ℝ)+1) := by
  obtain ⟨Q,hc,ha,hv,hm,h0,hinv,he⟩ := uniform_product_quantile hX hb htop
  have hpos (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) := (hm hu).1
  obtain ⟨K,hK,hpow,hr⟩ := convex_spectrum hc ha hv hpos h0
  have hstep (k : ℤ) : K.q 0 k = cosineCoeff (fun t => Q (2*‖t‖)) k := by
    rw [← power_one,hpow,sub_zero]
    simp only [pow_one]
  have h1 : Q 1 < 1 := by rw [quantile_one hX hm hinv]; exact zero_lt_one
  refine ⟨K,hK,?_,?_,fun n => (hr n).trans (he n)⟩
  · rw [hstep]
    exact folded_coeff_positive hc ha hv hpos h0 h1 1 (by omega)
  · intro hstrict k
    rw [hstep]
    have h := folded_coeff_positive hc ha hv hpos h0 h1 k.natAbs
      (fun _ => quantile_strict_chord hX hb hstrict hm hv h0 hinv)
    rw [Int.natCast_natAbs] at h
    rcases le_total 0 k with hk|hk
    · rwa [abs_of_nonneg hk] at h
    · rwa [abs_of_nonpos hk,cosineCoeff_neg] at h

theorem power_walk {d : ℝ} (hd : 2 ≤ d) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ 0 < K.q 0 1 ∧
      (2 < d → ∀ k, 0 < K.q 0 k) ∧ ∀ n : ℕ, K.power n 0 0 = (1+(n:ℝ))^(-(d/2)) := by
  rcases hd.eq_or_lt with h|h
  · subst d
    obtain ⟨K,hK,h1,_,he⟩ := hausdorff_walk (μ := Measure.dirac (0:ℝ))
      (X := fun _ => (1:ℝ)) measurable_const
      (ae_of_all _ fun _ => right_mem_Icc.mpr zero_le_one)
      (fun t ht => by simp [ht.2])
    refine ⟨K,hK,h1,fun h => False.elim (lt_irrefl _ h),fun n => ?_⟩
    rw [he]
    simp [add_comm,rpow_neg_one]
  have ha : 0 < d/2-1 := by linarith
  letI := isProbabilityMeasure_gammaMeasure ha one_pos
  obtain ⟨K,hK,h1,hp,he⟩ := hausdorff_walk (μ := gammaMeasure (d/2-1) 1)
    (X := fun x => exp (-x)) (by fun_prop) (gamma_exp_mem _)
    (fun t ht => (gamma_exp_top ha t ht).trans_le (measure_mono fun _ hw => hw.1))
  refine ⟨K,hK,h1,fun _ => hp (gamma_exp_top ha),fun n => ?_⟩
  have hn : 0 < 1+(n:ℝ) := by positivity
  rw [he,gamma_exp_moment ha,show -(d/2-1) = -(d/2)+1 by ring,
    rpow_add hn,rpow_one,add_comm (n:ℝ),mul_div_cancel_right₀ _ hn.ne']

end RandomWalks.IntegerWalk
