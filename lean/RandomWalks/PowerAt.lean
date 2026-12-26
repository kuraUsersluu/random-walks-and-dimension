import RandomWalks.LawClock

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! Positive power exponents. An equivalent logarithmic limit appears below. -/

/-- For positive indices, this is the real power n^p. -/
def growth (p : ℝ) (n : ℕ) := exp (p * log n)

namespace growth
variable {p q : ℝ}

lemma pos (p : ℝ) (n : ℕ) : 0 < growth p n := exp_pos _

lemma mono (hp : 0 < p) {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    growth p j ≤ growth p n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (by exact_mod_cast hjn)) hp.le)

lemma top (hp : 0 < p) : Tendsto (growth p) atTop atTop :=
  tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma absorb (h : p < q) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * growth p n ≤ growth q n := by
  filter_upwards [(top (sub_pos.mpr h)).eventually (eventually_ge_atTop C)]
    with n hn
  refine (mul_le_mul_of_nonneg_right hn (pos p n).le).trans_eq ?_
  unfold growth
  rw [←exp_add]
  congr 1
  ring

lemma index (p : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hp : 0 < p) {K : ℕ} (h : n ≤ K*m)
    (hn : 1 ≤ n) : growth p n ≤ growth p K * growth p m := by
  have hh : 0 < K := by
    by_contra! ht
    have : K = 0 := by omega
    subst K
    simp at h
    omega
  refine (mono hp hn h).trans_eq ?_
  unfold growth
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add,exp_add]

lemma log_add_one (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, log ((n:ℝ) + 1) ≤ growth p n := by
  have hp' : 0 < p/2 := by linarith
  filter_upwards [eventually_ge_atTop 1, absorb (show p/2 < p by linarith) ((2+p)/(p/2))]
    with n hn h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : log 2 ≤ log (n:ℝ) + 1 := by
    have h2 := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith [log_nonneg hn']
  apply le_trans _ h
  have hu : log ((n:ℝ)+1) ≤ log (n:ℝ) + log 2 := by
    rw [←log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  unfold growth
  rw [div_mul_eq_mul_div, le_div_iff₀ hp']
  have hf := add_one_le_exp (p/2*log n)
  nlinarith [mul_le_mul_of_nonneg_left (hu.trans (add_le_add (le_refl _) hl)) hp'.le,
    mul_le_mul_of_nonneg_left (show 1 ≤ exp (p/2*log n) by
      exact one_le_exp_iff.mpr (mul_nonneg hp'.le (log_nonneg hn'))) hp.le]
end growth

structure PowerAt (f : ℕ → ℝ) (a : ℝ) : Prop where
  positive : 0 < a
  lower : ∀ p, 0 < p → p < a → ∀ᶠ n : ℕ in atTop, growth p n ≤ f n
  upper : ∀ p, a < p → ∀ᶠ n : ℕ in atTop, f n ≤ growth p n

namespace PowerAt
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma tends (h : PowerAt f a) : Tendsto f atTop atTop := by
  have hp := h.positive
  have hq : 0 < a/2 := by linarith
  refine tendsto_atTop_mono' atTop (h.lower _ hq (by linarith)) (growth.top hq)

lemma exp_iff (ha : 0 < a) :
    PowerAt f a ↔ (∀ᶠ n in atTop, 0 < f n) ∧
        Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 a) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
  constructor
  · intro h
    have hv := h.tends.eventually (eventually_gt_atTop 0)
    refine ⟨hv,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro p hp
      obtain ⟨q,hq,haq⟩ := exists_between (max_lt hp ha)
      filter_upwards [h.lower q (lt_of_le_of_lt (le_max_right _ _) hq) haq,hn,hv]
        with n hh hn' hv'
      have hb := (le_log_iff_exp_le hv').mpr hh
      exact (lt_of_le_of_lt (le_max_left _ _) hq).trans_le ((le_div_iff₀ hn').mpr hb)
    · intro p hp
      obtain ⟨q,haq,hq⟩ := exists_between hp
      filter_upwards [h.upper _ haq,hn,hv] with n hh hn' hv'
      exact ((div_le_iff₀ hn').mpr ((log_le_iff_le_exp hv').mpr hh)).trans_lt hq
  · rintro ⟨hpos,h⟩
    obtain ⟨hl,hu⟩ := tendsto_order.mp h
    refine ⟨ha,?_,?_⟩
    · intro p _ hp
      filter_upwards [hl p hp,hn,hpos] with n hn' hlog hv
      exact (le_log_iff_exp_le hv).mp ((le_div_iff₀ hlog).mp hn'.le)
    · intro p hp
      filter_upwards [hu p hp,hn,hpos] with n hn' hlog hv
      exact (log_le_iff_le_exp hv).mp ((div_le_iff₀ hlog).mp hn'.le)
lemma add (hf : PowerAt f a) (hg : PowerAt g b) :
    PowerAt (fun n => f n + g n) (max a b) := by
  refine ⟨lt_of_lt_of_le hf.positive (le_max_left _ _), ?_, ?_⟩
  · intro p hp he
    rcases lt_max_iff.mp he with h|h
    · filter_upwards [hf.lower _ hp h,hg.tends.eventually (eventually_ge_atTop 0)]
        with n hl hn
      linarith
    · filter_upwards [hg.lower _ hp h,hf.tends.eventually (eventually_ge_atTop 0)]
        with n hl hn
      linarith
  · intro p hp
    obtain ⟨q,hq,hp'⟩ := exists_between hp
    filter_upwards [hf.upper _ (max_lt_iff.mp hq).1,hg.upper _ (max_lt_iff.mp hq).2,
      growth.absorb hp' 2] with n h1 h2 h3
    linarith

lemma lower_transfer (hf : PowerAt f a) {C B : ℝ} (hc : 0 < C)
    (h : ∀ᶠ n in atTop, f n ≤ C * g n + B) {p : ℝ} (hp : 0 < p) (ha : p < a) :
    ∀ᶠ n in atTop, growth p n ≤ g n := by
  obtain ⟨q,hq,hqa⟩ := exists_between ha
  filter_upwards [h, hf.lower _ (hp.trans hq) hqa, growth.absorb hq (2*C),
    hf.tends.eventually (eventually_ge_atTop (2*B))] with n hn h1 h2 h3
  exact le_of_mul_le_mul_left (by linarith : C * growth p n ≤ C * g n) hc

lemma transfer (hf : PowerAt f a) {C B D A : ℝ} (hc : 0 < C) (hd : 0 < D)
    (hl : ∀ᶠ n in atTop, f n ≤ C * g n + B)
    (hu : ∀ᶠ n in atTop, g n ≤ D * f n + A) : PowerAt g a := by
  refine ⟨hf.positive, fun _ hp ha => hf.lower_transfer hc hl hp ha, ?_⟩
  intro p hp
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  filter_upwards [hu, hf.upper _ hq,growth.absorb hqp (D+1),
      hf.tends.eventually (eventually_ge_atTop A)] with n hn hq' h1 h2
  linarith [mul_le_mul_of_nonneg_left hq' hd.le]

lemma ceiling (hf : PowerAt f a) {p : ℝ} (hp : a < p) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, f j ≤ growth p n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hf.upper _ hp)
  obtain ⟨C,hC⟩ := ((Set.finite_Iic m).image f).bddAbove
  filter_upwards [(growth.top (hf.positive.trans hp)).eventually (eventually_ge_atTop C)]
    with n hn
  intro j hj
  rcases le_or_gt j m with h|h
  · exact (hC (Set.mem_image_of_mem _ (Set.mem_Iic.mpr h))).trans hn
  · exact (hm j h.le).trans (growth.mono (hf.positive.trans hp) (by omega) hj)

end PowerAt

end RandomWalks
