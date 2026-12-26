import RandomWalks.GreenInterpolation
import RandomWalks.LogarithmicReturns

open MeasureTheory Real ProbabilityTheory Set Filter
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The complete range of first-return probabilities at each spectral
dimension at least two. -/

private theorem mix_to_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    (htop : ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w ∧ X w < 1})
    {p : Seq} {d q : ℝ}
    (he : ∀ n, p n = (∫ w, X w ^ n ∂μ) / ((n:ℝ)+1))
    (hp : Summable p) (hd : Dimension.Spectral p d) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ (∀ k, 0 < K.q 0 k) ∧
      Dimension.Spectral (fun n => K.power n 0 0) d ∧ HasSum (K.first 0) q := by
  have hG : 1 < 1/(1-q) := (one_lt_div (sub_pos.mpr hq.2)).mpr (by linarith [hq.1])
  obtain ⟨c,hc,r,hr,hs⟩ := interpolate_green hp hG
  obtain ⟨K,hK,hfull,hpow⟩ := insert_atom hX hb htop hr hc
  have hm (n : ℕ) : K.power n 0 0 = r * p n + (1-r) * atomReturn c n := by
    rw [hpow,he]
  have hsum : HasSum (fun n => K.power n 0 0) (1/(1-q)) := by
    simp_rw [hm]
    exact hs
  have hj := K.renewal 0
  have hret := hj.return_value hK.return_bounds.1 hsum.summable
  rw [hsum.tsum_eq,one_div_one_div,sub_sub_cancel] at hret
  refine ⟨K,hK,hfull,?_,(hj.first_total hK.return_bounds.1).1.hasSum_iff.mpr hret⟩
  obtain ⟨C,hC,hbound⟩ := atomReturn_bound hX hb hc (htop c hc)
  have hr' := sub_nonneg.mpr hr.2
  refine spectral_compare hd hr.1 (add_pos_of_pos_of_nonneg hr.1 (mul_nonneg hr' hC.le))
    (fun n => ?_) (fun n => ?_)
  · rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg hr'
      (div_nonneg (pow_nonneg hc.1 _) (by positivity)))
  · rw [hm,add_mul,mul_assoc (1-r),he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbound _) hr')

theorem transient_probability {d q : ℝ} (hd : 2 ≤ d) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ (∀ k, 0 < K.q 0 k) ∧
      Dimension.Spectral (fun n => K.power n 0 0) d ∧ HasSum (K.first 0) q := by
  rcases hd.eq_or_lt with hd'|hd'
  · subst d
    have ha := (by norm_num : (0:ℝ) < 2)
    letI := gammaMixture_probability ha
    obtain ⟨K,hK,_,he,hs,_,hr⟩ := logarithmic_returns ha
    refine mix_to_probability (X := fun x => exp (-x)) (by fun_prop)
      (gammaMixture_exp_mem 2) (gammaMixture_exp_top ha) (p := fun n => K.power n 0 0)
      ?_ ?_ hs hq
    · intro n
      dsimp only
      rw [he,gammaMixture_exp_moment ha,← logReturn_eq]
      rfl
    · by_contra h
      have h' := hr.mp (((K.renewal 0).return_iff hK.return_bounds.1).mpr h)
      norm_num at h'
  · have ha : 0 < d/2-1 := by linarith
    letI := isProbabilityMeasure_gammaMeasure ha one_pos
    let p (n : ℕ) := (1+(n:ℝ))^(-(d/2))
    have he (n : ℕ) : p n = (1+(n:ℝ))^(-(d/2)) := rfl
    refine mix_to_probability (X := fun x => exp (-x)) (by fun_prop)
      (gamma_exp_mem (d/2-1)) (gamma_exp_top ha) (p := p) ?_
      ((power_summable he).mpr hd') (power_dimension (by linarith) he) hq
    intro n
    have hn : 0 < 1+(n:ℝ) := by positivity
    rw [he,gamma_exp_moment ha,show -(d/2-1) = -(d/2)+1 by ring,
      rpow_add hn,rpow_one,add_comm (n:ℝ),mul_div_cancel_right₀ _ hn.ne']

theorem return_range {d q : ℝ} (hd : 2 ≤ d) :
    (∃ K : Counting.Kernel ℤ, IsWalk K ∧ (∀ k, 0 < K.q 0 k) ∧
      Dimension.Spectral (fun n => K.power n 0 0) d ∧ HasSum (K.first 0) q) ↔
    0 < q ∧ q ≤ 1 ∧ (2 < d → q < 1) := by
  constructor
  · rintro ⟨K,hK,hfull,hs,hq⟩
    have h := K.renewal 0
    have hp := hK.return_bounds.1
    have hle : q ≤ 1 := hq.tsum_eq.symm.trans_le (h.first_total hp).2
    refine ⟨?_,hle,fun hd' => hle.lt_of_ne ?_⟩
    · have h1 : K.first 0 1 = K.q 0 0 := by
        rw [show 1 = (0:ℕ)+1 by rfl,Counting.Kernel.first]
        simp only [Counting.Kernel.avoid,mul_ite,mul_one,mul_zero,tsum_ite_eq]
      exact ((hfull 0).trans_eq h1.symm).trans_le (hq.summable.le_tsum 1
        (fun n _ => h.f_nonneg n) |>.trans_eq hq.tsum_eq)
    · intro he
      have hsum := (Dimension.summable_even h.p_nonneg hK.return_bounds.2).mpr
        (Dimension.high_dimension h.p_nonneg hs hd')
      exact (h.return_iff hp).mp (hq.tsum_eq.trans he) hsum
  · rintro ⟨hp,hq,hlt⟩
    rcases hq.eq_or_lt with h|h
    · have hd' : d = 2 := le_antisymm (le_of_not_gt fun h' => (hlt h').ne h) hd
      subst d
      subst q
      obtain ⟨K,hK,hfull,_,hs,hsum,hr⟩ := logarithmic_returns (a := 1) one_pos
      exact ⟨K,hK,hfull,hs,hsum.hasSum_iff.mpr (hr.mpr le_rfl)⟩
    · exact transient_probability hd ⟨hp,h⟩

end RandomWalks.IntegerWalk
