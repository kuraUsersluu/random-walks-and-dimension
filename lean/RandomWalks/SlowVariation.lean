import RandomWalks.LocalLimits

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-!
Eliminating slow variation from the one-clock local tests.
At one half of the observation time the missing corner of a square
has mass (G_n - G_{n/2})². The same corner can be detected with a
survival probability.
-/

theorem cumul_succ (p : Seq) (n : ℕ) : cumul p (n+1) = cumul p n + p (n+1) :=
  sum_range_succ p (n+1)

theorem cumul_truncate {n a : ℕ} (ha : a ≤ n) (p : Seq) :
    cumul (truncate a p) n = cumul p a := by
  rw [← conv_ones, conv_truncate ha]
  simp [cumul]

theorem cumul_beyond {n a : ℕ} (ha : a ≤ n) (p : Seq) :
    cumul (beyond a p) n = cumul p n - cumul p a := by
  rw [← cumul_truncate ha p]
  simp [beyond, cumul, sum_sub_distrib]

theorem cumul_congr {p q : Seq} {n : ℕ} (h : ∀ k, k ≤ n → p k = q k) :
    cumul p n = cumul q n :=
  sum_congr rfl fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk))

theorem missing_corner {p : Seq} (hp : ∀ i, 0 ≤ p i) (n : ℕ) :
    cumul (conv p p) n + (cumul p n - cumul p (n/2))^2 ≤ cumul p n ^ 2 := by
  let q := truncate (n/2) p
  let z := beyond (n/2) p
  have eq : ∀ k, k ≤ n → conv p p k = conv q p k + conv z q k := by
    intro k hk
    have t : conv z z k = 0 := by
      apply sum_eq_zero
      intro i _
      rcases le_or_gt i (n/2) with hi | hi
      · rw [show z i = 0 from beyond_zero hi, zero_mul]
      · rw [show z (k-i) = 0 from beyond_zero (by omega : k-i ≤ n/2), mul_zero]
    have e : z = p - q := rfl
    rw [e, conv_sub, Pi.sub_apply] at t
    rw [sub_conv p q p, Pi.sub_apply] at t
    rw [e]
    linarith only [t]
  have v := (conv_sandwich (truncate_nonneg hp (n/2)) hp n).1
  have u := (conv_sandwich (beyond_nonneg hp (n/2)) (truncate_nonneg hp (n/2)) n).1
  rw [cumul_truncate (Nat.div_le_self n 2)] at v
  rw [cumul_beyond (Nat.div_le_self n 2), cumul_truncate (Nat.div_le_self n 2)] at u
  rw [cumul_congr (q := fun k => conv q p k + conv z q k) eq,
    show cumul (fun k => conv q p k + conv z q k) n =
      cumul (conv q p) n + cumul (conv z q) n by simp only [cumul, sum_add_distrib]]
  unfold q z
  linarith only [u,v]

theorem square_sum (p : Seq) (n : ℕ) :
    cumul p n ^ 2 ≤ ∑ i ∈ range (n+1), 2 * cumul p i * p i := by
  induction n with
  | zero =>
    simp [cumul]
    nlinarith [sq_nonneg (p 0)]
  | succ n ih =>
    rw [sum_range_succ, cumul_succ]
    linarith only [ih, sq_nonneg (p (n+1))]

theorem slow_of_half {p : Seq} (hp : ∀ i, 0 < p i)
    (hs : Tendsto (fun n => cumul p (n/2) / cumul p n) atTop (𝓝 1)) : Slow p := by
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have h := ((hs.comp (half.comp half)).mul (hs.comp half)).mul hs
  rw [one_mul, one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [show n/2/2/2 = n/8 by omega]
  have a := cumul_pos hp n
  have b := cumul_pos hp (n/2)
  have c := cumul_pos hp (n/2/2)
  field_simp

theorem slow_of_corner {p : Seq} (hp : ∀ i, 0 < p i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (cumul p n - cumul p (n/2))^2 ≤ ε * cumul p n ^ 2) : Slow p := by
  apply slow_of_half hp
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s, h1, h2⟩ := exists_between hr
    filter_upwards [h ((1-s)^2) (sq_pos_of_pos (sub_pos.mpr h2))] with n hn
    have u := mul_pos (sub_pos.mpr h2) (cumul_pos hp n)
    have t : cumul p n - cumul p (n/2) ≤ (1-s) * cumul p n := by
      apply le_of_sq_le_sq _ u.le
      rw [mul_pow]
      exact hn
    exact h1.trans_le ((le_div_iff₀ (cumul_pos hp n)).mpr (by linarith only [t]))
  · intro r hr
    exact Eventually.of_forall fun n => lt_of_le_of_lt
      ((div_le_one (cumul_pos hp n)).mpr
        (cumul_mono (fun i => (hp i).le) (Nat.div_le_self n 2))) hr

theorem slow_of_finite {p : Seq} (hp : ∀ i, 0 < p i) (hs : Summable p) : Slow p := by
  have g := cumul_limit hs.hasSum
  have z : 0 < ∑' i, p i :=
    (cumul_pos hp 0).trans_le (cumul_le (fun i => (hp i).le) hs.hasSum 0)
  have eighth : Tendsto (fun n : ℕ => n/8) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (8*b)] with n hn
    omega
  have t := (g.comp eighth).div g z.ne'
  rw [div_self z.ne'] at t
  exact t

theorem slow_of_bridge {p : Seq} (hp : ∀ i, 0 < p i)
    (hb : Tendsto (bridgeRatio p) atTop (𝓝 1)) : Slow p := by
  by_cases hs : Summable p
  · exact slow_of_finite hp hs
  have pos := fun i => (hp i).le
  have hg : Tendsto (cumul p) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg pos).mp hs).comp (tendsto_add_atTop_nat 1)
  apply slow_of_corner hp
  intro ε he
  let r := max (1-ε/2) 0
  have hr : r < 1 := max_lt (by linarith) zero_lt_one
  have hr0 : 0 ≤ r := le_max_right _ _
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hb.eventually_const_le hr)
  let C := r * ∑ i ∈ range k, 2 * cumul p i * p i
  filter_upwards [eventually_ge_atTop k, hg.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (C/(ε/2)))] with n hn hn1 hn2
  have bound : r * cumul p n ^ 2 ≤ C + cumul (conv p p) n := by
    apply (mul_le_mul_of_nonneg_left (square_sum p n) hr0).trans
    rw [← sum_range_add_sum_Ico _ (show k ≤ n+1 by omega), mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show Ico k (n+1) ⊆ range (n+1) from fun i hi =>
        mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ => conv_nonneg pos pos i))
    apply sum_le_sum
    intro i hi
    exact (le_div_iff₀ (mul_pos (mul_pos (by norm_num) (cumul_pos hp i)) (hp i))).mp
      (hk i (mem_Ico.mp hi).1)
  have C1 := (div_le_iff₀ (by linarith : 0 < ε/2)).mp hn2
  have C2 := mul_le_mul_of_nonneg_left (show cumul p n ≤ cumul p n ^ 2 by nlinarith) he.le
  have r1 := mul_le_mul_of_nonneg_right (show 1-ε/2 ≤ r from le_max_left _ _)
    (sq_nonneg (cumul p n))
  linarith only [bound, C1, C2, r1, missing_corner pos n]

end RandomWalks
