import RandomWalks.SlowVariation

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-!
The first return ratio and the expected number of visits on a renewal bridge.
The main theorem excludes neither bounded nor divergent Green sums.
Its hypotheses are coefficientwise, without a spectral representation.
-/

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

theorem survival_nonneg (hp : ∀ i, 0 < p i) (hm : Antitone p) (n : ℕ) :
    0 ≤ survival f n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [survival, cumul, h.f_zero]
  have t : cumul f n * p n ≤ conv f p n := by
    rw [cumul, sum_mul, conv]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le n i)) (h.f_nonneg i)
  rw [h.coeff n hn] at t
  apply sub_nonneg.mpr
  exact (mul_le_mul_iff_left₀ (hp n)).mp (by simpa only [one_mul] using t)

theorem half_survival (n : ℕ) :
    cumul p (n/2) * survival f n +
      (cumul p n - cumul p (n/2)) * survival f (n/2) ≤ 1 := by
  have hm : Antitone (survival f) := fun _ _ hxy =>
    sub_le_sub_left (cumul_mono h.f_nonneg hxy) 1
  have e := congrFun h.last_visit n
  change conv p (survival f) n = 1 at e
  rw [← e, conv, cumul, cumul, sum_range_sub_sum_range (Nat.succ_le_succ (Nat.div_le_self n 2)),
    sum_mul, sum_mul]
  have split :
      (∑ i ∈ range (n/2+1), p i * survival f (n-i)) +
        (∑ i ∈ range (n+1) with n/2+1 ≤ i, p i * survival f (n-i)) =
      ∑ i ∈ range (n+1), p i * survival f (n-i) := by
    rw [← sum_range_sub_sum_range (f := fun i => p i * survival f (n-i))
      (Nat.succ_le_succ (Nat.div_le_self n 2)), add_sub_cancel]
  refine le_trans ?_ split.le
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le n i)) (h.p_nonneg i)
  · apply sum_le_sum
    intro i hi
    rw [mem_filter] at hi
    exact mul_le_mul_of_nonneg_left (hm (by omega)) (h.p_nonneg i)

omit h in
private theorem green_step (hp : ∀ i, 0 < p i) (hm : Antitone p)
    {t : ℝ} (ht : t < 1) :
    ∀ᶠ n in atTop, t * cumul p (n+1) ≤ cumul p n := by
  have lt := sub_pos.mpr ht
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop (t/(1-t)))] with n hn
  have u : ((n:ℝ)+1) * p (n+1) ≤ cumul p n := by
    have v : ∑ _i ∈ range (n+1), p (n+1) ≤ cumul p n :=
      sum_le_sum fun i hi => hm (le_of_lt (mem_range.mp hi))
    simpa using v
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ lt).mp hn) (hp (n+1)).le
  rw [cumul_succ]
  linarith only [v, mul_le_mul_of_nonneg_left u lt.le]

/-- Lower estimates for first returns telescope in the reciprocal Green sum. -/
theorem tail_of_local (hp : ∀ i, 0 < p i) (hm : Antitone p)
    (hdiv : Tendsto (cumul p) atTop atTop)
    (hl : Tendsto (localRatio p f) atTop (𝓝 1)) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∀ᶠ n in atTop, t^2 ≤ cumul p n * survival f n := by
  have step : ∀ᶠ n in atTop,
      t^2 * (1/cumul p n - 1/cumul p (n+1)) ≤ survival f n - survival f (n+1) := by
    filter_upwards [green_step hp hm ht1,
      (tendsto_add_atTop_nat 1).eventually (hl.eventually_const_le ht1)] with n hn hloc
    have g := cumul_pos hp n
    have g' := cumul_pos hp (n+1)
    have a := (le_div_iff₀ (hp (n+1))).mp hloc
    have d : survival f n - survival f (n+1) = f (n+1) := by
      unfold survival
      rw [cumul_succ]
      ring
    rw [d]
    apply le_trans _ ((div_le_iff₀ (sq_pos_of_pos g')).mpr (by
      simpa only [mul_comm (f (n+1))] using a) :
      t*p (n+1)/(cumul p (n+1))^2 ≤ f (n+1))
    have e : 1/cumul p n - 1/cumul p (n+1) =
        p (n+1)/(cumul p n * cumul p (n+1)) := by
      field_simp
      linarith only [cumul_succ p n]
    rw [e]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hn (hp (n+1)).le]
  obtain ⟨k, hk⟩ := eventually_atTop.mp step
  filter_upwards [eventually_ge_atTop k] with n hn
  have tmono : ∀ m, n ≤ m →
      t^2 * (1/cumul p n - 1/cumul p m) ≤ survival f n - survival f m := by
    intro m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      linarith only [ih, hk m (hn.trans hnm)]
  have lim : Tendsto (fun m => t^2 * (1/cumul p n - 1/cumul p m)) atTop
      (𝓝 (t^2 * (1/cumul p n))) := by
    have v : Tendsto (fun m => 1 / cumul p m) atTop (𝓝 0) := by
      simpa only [one_div] using hdiv.inv_tendsto_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / cumul p n) |>.sub v).const_mul (t^2)
  have ub : t^2 * (1/cumul p n) ≤ survival f n := by
    apply le_of_tendsto lim
    filter_upwards [eventually_ge_atTop n] with m hnm
    exact (tmono m hnm).trans (sub_le_self _ (h.survival_nonneg hp hm m))
  rw [← mul_div_assoc, mul_one] at ub
  rw [mul_comm]
  exact (div_le_iff₀ (cumul_pos hp n)).mp ub

theorem slow_of_local (hp : ∀ i, 0 < p i) (hm : Antitone p)
    (hl : Tendsto (localRatio p f) atTop (𝓝 1)) : Slow p := by
  by_cases hs : Summable p
  · exact slow_of_finite hp hs
  have hg : Tendsto (cumul p) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg h.p_nonneg).mp hs).comp (tendsto_add_atTop_nat 1)
  apply slow_of_corner hp
  intro ε he
  have one : 0 < 1+ε := by linarith
  have div : 1/(1+ε) < 1 := (div_lt_one one).mpr (by linarith)
  obtain ⟨t, ht, ht1, hdt⟩ := square_choice (div_pos zero_lt_one one) div
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.tail_of_local hp hm hg hl ht ht1)
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  have gn := cumul_pos hp n
  have ga := cumul_pos hp (n/2)
  have d := cumul_mono h.p_nonneg (Nat.div_le_self n 2)
  have hleft := mul_le_mul_of_nonneg_right (hN n (by omega)) (sq_nonneg (cumul p (n/2)))
  have hright := mul_le_mul_of_nonneg_right (hN (n/2) (by omega))
    (mul_nonneg gn.le (sub_nonneg.mpr d))
  have top := mul_le_mul_of_nonneg_right (h.half_survival n) (mul_pos ga gn).le
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ one).mp hdt) (mul_pos ga gn).le
  have b := mul_le_mul_of_nonneg_right d (mul_pos (sq_pos_of_pos ht) (mul_pos he gn)).le
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith only [hleft, hright, top, v, b]

/-- The two limits are equivalent with no prior regular variation or
divergence assumption on the Green sum. Either forces slow variation. -/
theorem local_criterion (hp : ∀ i, 0 < p i) (hm : Antitone p)
    (hf : ∃ k, ∀ i j, k ≤ i → i ≤ j → f j ≤ f i) :
    Tendsto (localRatio p f) atTop (𝓝 1) ↔ Tendsto (bridgeRatio p) atTop (𝓝 1) := by
  refine ⟨fun hl => h.bridge_of_local hp hm (h.slow_of_local hp hm hl) hl, ?_⟩
  exact fun hb => h.local_of_bridge hp hm (slow_of_bridge hp hb) hf hb

end Renewal
end RandomWalks
