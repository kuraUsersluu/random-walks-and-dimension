import RandomWalks.Windows

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-! One-clock local first-return criterion.
For a renewal with positive nonincreasing ordinary probabilities and
eventually nonincreasing first-return probabilities, slow variation of G
allows the expected bridge visit count to serve as an exact criterion. -/

def localRatio (p f : Seq) : Seq := fun n => cumul p n ^ 2 * f n / p n
def bridgeRatio (p : Seq) : Seq := fun n => conv p p n / (2 * cumul p n * p n)

/-- Clearing denominators in a limit at one. -/
theorem ratio_limit {x y : Seq} (hy : ∀ n, 0 < y n)
    (lo : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, r * y n ≤ x n)
    (up : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, r * x n ≤ y n) :
    Tendsto (fun n => x n / y n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨r, hl, hr⟩ := exists_between (max_lt hc zero_lt_one)
    filter_upwards [lo r (lt_of_le_of_lt (le_max_right _ _) hl) hr] with n hn
    exact lt_of_lt_of_le ((le_max_left _ _).trans_lt hl) ((le_div_iff₀ (hy n)).mpr hn)
  · intro c hc
    have c0 : 0 < c := zero_lt_one.trans hc
    obtain ⟨r, hl, hr⟩ := exists_between ((div_lt_one c0).mpr hc)
    have hr0 := (div_pos zero_lt_one c0).trans hl
    filter_upwards [up r hr0 hr] with n hn
    apply (div_lt_iff₀ (hy n)).mpr
    apply (mul_lt_mul_iff_right₀ hr0).mp
    have t := mul_lt_mul_of_pos_right ((div_lt_iff₀ c0).mp hl) (hy n)
    linarith only [hn, t]

theorem square_choice {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r ≤ t^2 := by
  refine ⟨(1+r)/2, by positivity, by linarith, ?_⟩
  nlinarith [sq_nonneg (1-r)]

theorem bridge_ceiling {p : Seq} (hp : ∀ i, 0 < p i) (hs : Slow p)
    (hb : Tendsto (bridgeRatio p) atTop (𝓝 1)) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ m in atTop, ∀ n, m/8 ≤ n →
      conv p p m ≤ 2 * (1+γ) * cumul p n * p m := by
  have h : (1+γ/2)/(1+γ) < 1 := (div_lt_one (by linarith : 0 < 1+γ)).mpr (by linarith)
  filter_upwards [hs.lower hp h, (tendsto_order.mp hb).2 (1+γ/2) (by linarith)]
    with m hlow hupper n hn
  have cg := cumul_pos hp m
  have cp := hp m
  have t := (div_lt_iff₀ (by positivity : 0 < 2 * cumul p m * p m)).mp hupper
  have u := hlow n hn
  rw [div_mul_eq_mul_div] at u
  have v := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < 1+γ)).mp u) cp.le
  linarith only [t, v]

/-- The excess bridge count controls the loss in the forward time shift.
Here x = p n, y = p (n+s), B = G_b and S = G_s. -/
private theorem shift_estimate {G S B x y δ θ : ℝ}
    (g : 0 < G) (hy : 0 < y) (hxy : y ≤ x) (hd : 0 < δ)
    (ht : 0 < θ) (ht1 : θ ≤ 1/2)
    (b : (1-θ*δ)*G ≤ B) (s : S ≤ (1-δ)*G)
    (h : S*y + (B-S)*x ≤ (1+θ*δ)*G*y) :
    (1-4*θ)*x ≤ y := by
  have gap : δ*G/2 ≤ B-S := by
    linarith only [s, b, mul_le_mul_of_nonneg_right ht1 (mul_pos hd g).le]
  have a := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr hxy)
  have c := mul_le_mul_of_nonneg_right b hy.le
  apply (mul_le_mul_iff_right₀ (mul_pos hd g)).mp
  linarith only [a, c, h, mul_le_mul_of_nonneg_left hxy (mul_pos ht (mul_pos hd g)).le]

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

/-- Necessity only uses monotonicity of ordinary visits. -/
theorem bridge_of_local (hp : ∀ i, 0 < p i) (hm : Antitone p) (hs : Slow p)
    (hl : Tendsto (localRatio p f) atTop (𝓝 1)) :
    Tendsto (bridgeRatio p) atTop (𝓝 1) := by
  apply ratio_limit (x := conv p p) (y := fun n => 2*cumul p n*p n)
    (fun n => mul_pos (mul_pos (by norm_num) (cumul_pos hp _)) (hp _))
  · intro r _ hr
    filter_upwards [hs.lower hp hr, eventually_ge_atTop 1] with n hn h1
    rw [conv_split (by omega : 2*(n/4) < n)]
    have c := conv_nonneg (beyond_nonneg h.p_nonneg (n/4))
      (beyond_nonneg h.p_nonneg (n/4)) n
    have b := conv_edge h.p_nonneg hm (by omega : n/4 ≤ n)
    have d := mul_le_mul_of_nonneg_right (hn (n/4) (by omega)) (h.p_nonneg n)
    linarith only [b,c,d]
  · intro r hr hr1
    obtain ⟨t, ht, ht1, tr⟩ := square_choice hr hr1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually_const_le ht1)
    filter_upwards [hs.lower hp ht1, eventually_ge_atTop (4*N+1)] with n hn h1
    have gn := cumul_pos hp n
    have ga := cumul_pos hp (n/4)
    have b : ∀ k, n/4 < k → k ≤ n → t / cumul p n ^ 2 * p k ≤ f k := by
      intro k hk kn
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos gn)).mpr
      have l := (le_div_iff₀ (hp k)).mp (hN k (by omega))
      have c := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (cumul_pos hp k).le (cumul_mono h.p_nonneg kn) 2)
        (h.f_nonneg k)
      linarith only [l, c]
    have a := h.conv_upper hm (by omega : 2*(n/4) < n) b
    rw [div_mul_eq_mul_div] at a
    have u := (div_le_iff₀ (sq_pos_of_pos gn)).mp a
    have d := hn (n/4) (by omega)
    have cn := conv_nonneg h.p_nonneg h.p_nonneg n
    have v : r * cumul p n ≤ t * cumul p (n/4) := by
      linarith only [mul_le_mul_of_nonneg_right tr gn.le, mul_le_mul_of_nonneg_left d ht.le]
    have w := mul_le_mul_of_nonneg_right v cn
    have z := mul_le_mul_of_nonneg_left u ga.le
    have e := mul_le_mul_of_nonneg_right (h.escape_bound (n/4))
      (mul_nonneg (h.p_nonneg n) (sq_nonneg (cumul p n)))
    apply (mul_le_mul_iff_right₀ gn).mp
    linarith only [w, z, e]

/-- Sufficiency remains valid for a defective renewal and for finite G.
The proof uses a moving cut selected by the value of G. -/
theorem local_of_bridge (hp : ∀ i, 0 < p i) (hm : Antitone p) (hs : Slow p)
    (hf : ∃ k, ∀ i j, k ≤ i → i ≤ j → f j ≤ f i)
    (hb : Tendsto (bridgeRatio p) atTop (𝓝 1)) :
    Tendsto (localRatio p f) atTop (𝓝 1) := by
  obtain ⟨k, hmono⟩ := hf
  apply ratio_limit (x := fun n => cumul p n ^ 2 * f n) (y := p) hp
  · intro r hr hr1
    let θ := (1-r)/10
    have ht : 0 < θ := by unfold θ; linarith
    have ht1 : θ ≤ 1/2 := by unfold θ; linarith
    obtain ⟨δ, hd, hd1, hw⟩ := hs.window hp (by linarith : 0 < 1-θ) (by linarith)
    have hg := mul_pos ht hd
    obtain ⟨N, hN⟩ := eventually_atTop.mp (bridge_ceiling hp hs hb hg)
    filter_upwards [hw, hs.lower hp (show 1-θ*δ < 1 by linarith),
      eventually_ge_atTop (N+k+1)] with n hw' hv hn
    obtain ⟨a, ha, a1, a2⟩ := hw'
    have gn := cumul_pos hp n
    have c := hN (n+4*a) (by omega) n (by omega)
    have sm : 4*a ≤ n/4 := by
      by_contra! hlt
      have b := hv (n/4) (by omega)
      have eq := cumul_mono h.p_nonneg hlt.le
      linarith only [eq, b, a2, mul_le_mul_of_nonneg_right ht1 (mul_pos hd gn).le,
        mul_pos hd gn]
    have fw := conv_forward h.p_nonneg hm sm (Nat.div_le_self n 4)
    have co : cumul p (4*a)*p (n+4*a) +
        (cumul p (n/4)-cumul p (4*a))*p n ≤ (1+θ*δ)*cumul p n*p (n+4*a) := by
      have cc := c
      rw [conv_split (by omega : 2*(n/4) < n+4*a)] at cc
      have mid := conv_nonneg (beyond_nonneg h.p_nonneg (n/4))
        (beyond_nonneg h.p_nonneg (n/4)) (n+4*a)
      linarith only [cc, mid, fw]
    have fwd := shift_estimate gn (hp (n+4*a)) (hm (by omega : n ≤ n+4*a)) hd ht ht1
      (hv (n/4) (by omega)) a2 co
    have low := h.bridge_lower hm (show 4*a < n+4*a by omega)
      (fun i h1 _ => hmono _ i (by omega) h1)
    rw [Nat.add_sub_cancel] at low
    have lv := mul_le_mul_of_nonneg_right a1 (h.p_nonneg (n+4*a))
    have g2 := cumul_mono h.p_nonneg (show 2*a ≤ n by omega)
    have gu := cumul_mono h.p_nonneg (show a ≤ n by omega)
    have ub := mul_le_mul gu (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cumul_pos hp _).le g2 2) (h.f_nonneg n))
      (mul_nonneg (sq_nonneg _) (h.f_nonneg n)) gn.le
    have gap := mul_le_mul_of_nonneg_right hd1
      (mul_pos ht (mul_pos gn (hp (n+4*a)))).le
    have df : (1-5*θ)*p (n+4*a) ≤ cumul p n ^ 2 * f n := by
      apply (mul_le_mul_iff_right₀ gn).mp
      linarith only [gap, ub, lv, low, c]
    have est := mul_le_mul_of_nonneg_left (hm (by omega : n ≤ n+4*a)) ht.le
    have extra : 0 ≤ θ * p n := mul_nonneg ht.le (h.p_nonneg _)
    have e : r = 1-10*θ := by unfold θ; ring
    rw [e]
    linarith only [est, extra, df, fwd]
  · intro r hr hr1
    obtain ⟨t, ht, ht1, tr⟩ := square_choice hr hr1
    filter_upwards [hs.lower hp ht1, eventually_ge_atTop (2*k+1)] with n hn h1
    have htop := h.bridge_upper (show 2*(n/4) < n by omega)
      (fun i hi hin => hmono _ n (by omega) hin)
    have u := pow_le_pow_left₀ (mul_pos ht (cumul_pos hp n)).le (hn (n/4) (by omega)) 2
    have v := mul_le_mul_of_nonneg_right tr (sq_nonneg (cumul p n))
    have w : r * cumul p n ^ 2 ≤ cumul p (n/4) ^ 2 := by linarith only [u,v]
    linarith only [htop, mul_le_mul_of_nonneg_right w (h.f_nonneg n)]

theorem local_iff_bridge (hp : ∀ i, 0 < p i) (hm : Antitone p) (hs : Slow p)
    (hf : ∃ k, ∀ i j, k ≤ i → i ≤ j → f j ≤ f i) :
    Tendsto (localRatio p f) atTop (𝓝 1) ↔ Tendsto (bridgeRatio p) atTop (𝓝 1) :=
  ⟨h.bridge_of_local hp hm hs, h.local_of_bridge hp hm hs hf⟩

end Renewal
end RandomWalks
