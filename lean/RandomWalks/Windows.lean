import RandomWalks.Bridge

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-! A fixed loss in the Green sum leaves a positive mass of lags
with which to control the forward ratio. No log-convexity is used. -/

/-- One test for slow variation, using just a fixed contraction of time. -/
def Slow (p : Seq) : Prop :=
  Tendsto (fun n => cumul p (n / 8) / cumul p n) atTop (𝓝 1)

theorem cumul_pos {p : Seq} (hp : ∀ i, 0 < p i) (n : ℕ) : 0 < cumul p n := by
  have t := cumul_mono (fun i => (hp i).le) (Nat.zero_le n)
  exact lt_of_lt_of_le (by simpa [cumul] using hp 0) t

theorem Slow.lower {p : Seq} (hs : Slow p) (hp : ∀ i, 0 < p i)
    {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, ∀ k, n/8 ≤ k → r * cumul p n ≤ cumul p k := by
  filter_upwards [Tendsto.eventually_const_le hr hs] with n hn k hk
  exact ((le_div_iff₀ (cumul_pos hp n)).mp hn).trans
    (cumul_mono (fun i => (hp i).le) hk)

/-- A short initial interval carrying at least r times the Green sum.
Even its fourfold enlargement leaves a uniform positive fraction outside. -/
theorem Slow.window {p : Seq} (hs : Slow p) (hp : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n in atTop, ∃ a : ℕ,
      a ≤ n/8 ∧ r * cumul p n ≤ cumul p a ∧
      cumul p (4*a) ≤ (1-δ) * cumul p n := by
  classical
  obtain ⟨t, hrt, ht⟩ := exists_between hr1
  have ht0 := hr.trans hrt
  have h1 : r/t < 1 := (div_lt_one ht0).mpr hrt
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs.lower hp ht)
  let b := 4*(M+1)
  have hstep : cumul p b < cumul p (b+1) := by
    unfold cumul
    rw [sum_range_succ p (b+1)]
    exact lt_add_of_pos_right _ (hp _)
  have hnear := (div_lt_one (cumul_pos hp (b+1))).mpr hstep
  let δ := min (1-r/t) (1-cumul p b/cumul p (b+1))
  have hd : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr hnear)
  have hd1 : δ ≤ 1 := (min_le_left _ _).trans (sub_le_self _ (div_pos hr ht0).le)
  refine ⟨δ, hd, hd1, ?_⟩
  filter_upwards [hs.lower hp hr1, eventually_ge_atTop (b+1)] with n hn hnb
  have ex : ∃ a : ℕ, r * cumul p n ≤ cumul p a := ⟨n/8, hn _ le_rfl⟩
  let a := Nat.find ex
  have has : r * cumul p n ≤ cumul p a := Nat.find_spec ex
  refine ⟨a, Nat.find_min' ex (hn _ le_rfl), has, ?_⟩
  have gm := cumul_mono (fun i => (hp i).le)
  by_cases small : a ≤ M+1
  · have h4 : 4*a ≤ b := by unfold b; omega
    have near : cumul p b / cumul p (b+1) ≤ 1-δ := by
      linarith only [show δ ≤ 1-cumul p b/cumul p (b+1) from min_le_right _ _]
    exact (gm h4).trans (((div_le_iff₀ (cumul_pos hp (b+1))).mp near).trans
      (mul_le_mul_of_nonneg_left (gm hnb) (sub_nonneg.mpr hd1)))
  · have hprev : cumul p (a-1) < r * cumul p n :=
      lt_of_not_ge (Nat.find_min ex (show a-1 < a by omega))
    have low := hM (4*a) (by omega) (a-1) (by omega)
    have hfar : r/t ≤ 1-δ := by
      linarith only [show δ ≤ 1-r/t from min_le_left _ _]
    apply (mul_le_mul_iff_right₀ ht0).mp
    have q := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht0).mp hfar) (cumul_pos hp n).le
    linarith only [q, low, hprev]

/-- The part of the left convolution edge at lags from s+1 to b
sees the larger value p n in the bridge of length n+s. -/
theorem conv_forward {p : Seq} (hp : ∀ i, 0 ≤ p i) (hm : Antitone p)
    {n s b : ℕ} (hsb : s ≤ b) (hb : b ≤ n) :
    cumul p s * p (n+s) + (cumul p b - cumul p s) * p n ≤
      conv (truncate b p) p (n+s) := by
  rw [conv_truncate (show b ≤ n+s by omega), cumul, cumul,
    sum_range_sub_sum_range (Nat.succ_le_succ hsb),
    sum_mul, sum_mul]
  have t :
      (∑ k ∈ range (s+1), p k * p (n+s-k)) +
        (∑ k ∈ range (b+1) with s+1 ≤ k, p k * p (n+s-k)) =
      ∑ k ∈ range (b+1), p k * p (n+s-k) := by
    rw [← sum_range_sub_sum_range (f := fun k => p k * p (n+s-k))
      (Nat.succ_le_succ hsb), add_sub_cancel]
  refine le_trans ?_ t.le
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le _ _)) (hp _)
  · apply sum_le_sum
    intro i hi
    rw [mem_filter] at hi
    exact mul_le_mul_of_nonneg_left (hm (by omega)) (hp i)

end RandomWalks
