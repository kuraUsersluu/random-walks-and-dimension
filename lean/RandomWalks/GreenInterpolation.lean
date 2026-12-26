import RandomWalks.MomentAtom
import RandomWalks.PowerReturns

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Varying the total Green mass without changing the spectral dimension. -/

lemma atomReturn_summable {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    Summable (atomReturn c) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hc.1 _) (by positivity))
    (fun n => ?_) (summable_geometric_of_lt_one hc.1 hc.2)
  exact div_le_self (pow_nonneg hc.1 _) (by simp)

lemma atomReturn_zero : (∑' n, atomReturn 0 n) = 1 := by
  rw [tsum_eq_single 0]
  · simp [atomReturn]
  · exact fun n hn => by simp [atomReturn,zero_pow hn]

lemma atomReturn_unbounded (G : ℝ) :
    ∃ c ∈ Ico (0:ℝ) 1, G < ∑' n, atomReturn c n := by
  have he (n : ℕ) : atomReturn 1 n = (1+(n:ℝ))^(-((2:ℝ)/2)) := by
    simp [atomReturn,rpow_neg_one,add_comm]
  have hd : ¬ Summable (atomReturn 1) := (power_summable he).not.mpr (lt_irrefl _)
  obtain ⟨N,hN⟩ : ∃ N, G < ∑ n ∈ Finset.range N, atomReturn 1 n := by
    by_contra! h
    exact hd (summable_of_sum_range_le (fun n => by unfold atomReturn; positivity) h)
  have hcont : Continuous (fun c => ∑ n ∈ Finset.range N, atomReturn c n) := by
    unfold atomReturn
    fun_prop
  have hlo : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 < c :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hlim : ∀ᶠ c in 𝓝[<] (1:ℝ), G < ∑ n ∈ Finset.range N, atomReturn c n :=
    (hcont.continuousAt.eventually (eventually_gt_nhds hN)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,h,hc'⟩ := (hlo.and (hlim.and self_mem_nhdsWithin)).exists
  have hc'' : c ∈ Ico (0:ℝ) 1 := ⟨hc.le,hc'⟩
  exact ⟨c,hc'',h.trans_le ((atomReturn_summable hc'').sum_le_tsum _ fun _ _ =>
    div_nonneg (pow_nonneg hc.le _) (by positivity))⟩

theorem interpolate_green {p : Seq} (hp : Summable p) {G : ℝ} (hG : 1 < G) :
    ∃ c ∈ Ico (0:ℝ) 1, ∃ r ∈ Ioc (0:ℝ) 1,
      HasSum (fun n => r * p n + (1-r) * atomReturn c n) G := by
  let B := ∑' n, p n
  have h (c : ℝ) (hc : c ∈ Ico (0:ℝ) 1) (r : ℝ)
      (he : r*B + (1-r)*(∑' n, atomReturn c n) = G) :
      HasSum (fun n => r * p n + (1-r) * atomReturn c n) G := by
    exact he ▸ (hp.hasSum.mul_left r).add ((atomReturn_summable hc).hasSum.mul_left (1-r))
  rcases le_or_gt G B with hle|hlt
  · have hb : 0 < B-1 := sub_pos.mpr (hG.trans_le hle)
    have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
    refine ⟨0,h0,(G-1)/(B-1),⟨div_pos (sub_pos.mpr hG) hb,
      (div_le_one hb).mpr (by linarith)⟩,h _ h0 _ ?_⟩
    rw [atomReturn_zero]
    field_simp
    ring
  · obtain ⟨c,hc,hc'⟩ := atomReturn_unbounded G
    let A := ∑' n, atomReturn c n
    have ha : 0 < A-G := sub_pos.mpr hc'
    have hb : 0 < A-B := by linarith
    refine ⟨c,hc,(A-G)/(A-B),⟨div_pos ha hb,(div_le_one hb).mpr (by linarith)⟩,h _ hc _ ?_⟩
    change (A-G)/(A-B)*B + (1-(A-G)/(A-B))*A = G
    field_simp
    ring

lemma spectral_compare {p q : Seq} {d r C : ℝ} (hp : Dimension.Spectral p d)
    (hr : 0 < r) (hC : 0 < C) (hlo : ∀ n, r * p n ≤ q n) (hhi : ∀ n, q n ≤ C * p n) :
    Dimension.Spectral q d := by
  have hq : ∀ᶠ n in atTop, 0 < Dimension.evenPart q n :=
    hp.1.mono fun n hn => (mul_pos hr hn).trans_le (hlo (2*n))
  have hlim (a : ℝ) : Tendsto (fun n : ℕ =>
      -2*log (Dimension.evenPart p n)/log n - (2*log a)/log n) atTop (𝓝 d) := by
    simpa only [sub_zero] using hp.2.sub
      ((tendsto_const_nhds (x := 2*log a)).div_atTop Dimension.log_scale)
  refine ⟨hq,tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C) (hlim r) ?_ ?_⟩
  · filter_upwards [hp.1,hq,Dimension.log_scale.eventually (eventually_gt_atTop 0)]
      with n hn hn' hlog
    change 0 < p (2*n) at hn
    have h := log_le_log hn' (hhi (2*n))
    change log (q (2*n)) ≤ log (C*p (2*n)) at h
    rw [log_mul hC.ne' hn.ne'] at h
    simp only [Dimension.evenPart,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) hlog.le
  · filter_upwards [hp.1,Dimension.log_scale.eventually (eventually_gt_atTop 0)]
      with n hn hlog
    change 0 < p (2*n) at hn
    have h := log_le_log (mul_pos hr hn) (hlo (2*n))
    change log (r*p (2*n)) ≤ log (q (2*n)) at h
    rw [log_mul hr.ne' hn.ne'] at h
    simp only [Dimension.evenPart,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) hlog.le

end RandomWalks.IntegerWalk
