import RandomWalks.HausdorffWalk
import RandomWalks.WalkFourier
import RandomWalks.DimensionKernel

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The Hausdorff endpoint criterion and the power law, including the
spectral dimension and the total first-return mass. -/

theorem hausdorff_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1) :
    (∃ K : Counting.Kernel ℤ, IsWalk K ∧
      ∀ n : ℕ, K.power n 0 0 = (∫ w, X w ^ n ∂μ) / ((n:ℝ)+1)) ↔
    ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w} := by
  constructor
  · rintro ⟨K,hK,he⟩
    exact necessary_endpoint hb hK he
  · intro ht
    obtain ⟨K,hK,_,_,he⟩ := hausdorff_walk hX hb ht
    exact ⟨K,hK,he⟩

lemma power_dimension {d : ℝ} (hd : 0 ≤ d) {p : Seq}
    (he : ∀ n : ℕ, p n = (1+(n:ℝ))^(-(d/2))) : Dimension.Spectral p d := by
  refine ⟨Eventually.of_forall fun n => ?_,?_⟩
  · rw [Dimension.evenPart,he]
    positivity
  have hlim : Tendsto (fun n : ℕ => d + (d*log 3)/log n) atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := d)).add
      ((tendsto_const_nhds (x := d*log 3)).div_atTop Dimension.log_scale)
  have hb : ∀ᶠ n : ℕ in atTop,
      d ≤ -2*log (Dimension.evenPart p n)/log n ∧
      -2*log (Dimension.evenPart p n)/log n ≤ d + (d*log 3)/log n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
    have hlog := log_pos h1
    have hlo := log_le_log (by positivity : (0:ℝ) < n)
      (by linarith : (n:ℝ) ≤ 1+2*n)
    have hhi := log_le_log (by positivity : (0:ℝ) < 1+2*n)
      (by linarith : (1:ℝ)+2*n ≤ 3*n)
    rw [log_mul (by norm_num) (by positivity)] at hhi
    rw [Dimension.evenPart,he,Nat.cast_mul,Nat.cast_ofNat,rpow_def_of_pos (by positivity),
      log_exp]
    constructor
    · rw [le_div_iff₀ hlog]
      linarith only [mul_le_mul_of_nonneg_left hlo hd]
    · rw [div_le_iff₀ hlog,add_mul,div_mul_cancel₀ _ hlog.ne']
      linarith only [mul_le_mul_of_nonneg_left hhi hd]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

lemma power_summable {d : ℝ} {p : Seq}
    (he : ∀ n : ℕ, p n = (1+(n:ℝ))^(-(d/2))) : Summable p ↔ 2 < d := by
  have hp : p = fun n => Dimension.decay (d/2) (n+1) := by
    funext n
    rw [he,Dimension.decay,Nat.cast_succ,add_comm (n:ℝ)]
  rw [hp,summable_nat_add_iff,Dimension.summable_decay]
  constructor <;> intro h <;> linarith

/-- The denominator in the transient case is the defining series
for the Riemann zeta function at d/2. -/
theorem power_returns {d : ℝ} (hd : 2 ≤ d) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ 0 < K.q 0 1 ∧
      (2 < d → ∀ k, 0 < K.q 0 k) ∧
      (∀ n : ℕ, K.power n 0 0 = (1+(n:ℝ))^(-(d/2))) ∧
      Dimension.Spectral (fun n => K.power n 0 0) d ∧
      Summable (K.first 0) ∧
      (∑' n, K.first 0 n) =
        if d = 2 then 1 else 1 - 1 / (∑' n : ℕ, (1+(n:ℝ))^(-(d/2))) := by
  obtain ⟨K,hK,h1,hfull,he⟩ := power_walk hd
  have hp (n : ℕ) : K.power n 0 0 ≤ 1 := by
    rw [he]
    exact rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  have h := K.renewal 0
  have hs := power_summable (p := fun n => K.power n 0 0) he
  refine ⟨K,hK,h1,hfull,he,power_dimension (by linarith) he,(h.first_total hp).1,?_⟩
  split
  · next hd' => exact (h.return_iff hp).mpr (hs.not.mpr (by linarith))
  · next hd' =>
    have hsum := hs.mpr (lt_of_le_of_ne hd (Ne.symm hd'))
    simpa only [he] using h.return_value hp hsum

end RandomWalks.IntegerWalk
