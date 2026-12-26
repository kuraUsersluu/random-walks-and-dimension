import RandomWalks.DriftGain
import RandomWalks.LengthEntropy
import RandomWalks.EntropyPower
import RandomWalks.CompareExponents
import RandomWalks.ExponentRegion

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Necessary inequalities on an arbitrary group and the conditional region theorem. -/
variable {G : Type*} [Group G] {μ : Law G} {d : WordLength G}
  {α β γ : ℝ}

lemma Symmetric.peak_cost (h : μ.Symmetric) (n : ℕ) : μ.cost n ≤ μ.evenCost n := by
  have hb : (μ.walk n).collision ≤ exp (-μ.cost n) :=
    (μ.walk n).avg_le (fun x _ => μ.peak_bound n x)
  rw [μ.cost_eq] at hb
  rw [evenCost,info,h.return_eq]
  exact neg_le_neg (log_le_log (collision_pos _) hb)

namespace Exponents

theorem entropy_le_one (he : PowerAt (fun n => (μ.walk n).entropy) β) : β ≤ 1 := by
  apply he.compare PowerAt.nat (B := 0) (C := μ.entropy+1)
    (by linarith [μ.entropy_nonneg])
  apply Eventually.of_forall
  intro n
  have h := μ.entropy_mul 1 n
  rw [mul_one,μ.walk_one] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem entropy_le_speed (he : PowerAt (fun n => (μ.walk n).entropy) β)
    (hd : ∀ p : ℝ, α < p → ∀ᶠ n in atTop, μ.drift d n ≤ growth p n) : β ≤ α := by
  by_contra! h
  obtain ⟨p,hp,hpb⟩ := exists_between (max_lt h he.positive)
  obtain ⟨hp1,hp0⟩ := max_lt_iff.mp hp
  let C := log (2*(d.alphabet.card:ℝ))
  have hc : 0 ≤ C := log_nonneg (by
    have : (1:ℝ) ≤ d.alphabet.card := by exact_mod_cast d.alphabet_pos
    linarith)
  apply hpb.not_ge
  apply he.compare (growth.power hp0) (C := C+1) (B := log 2) (by linarith)
  filter_upwards [hd p hp1] with n hn
  have ht : (μ.walk n).entropy ≤ log 2 + C * μ.drift d n := d.entropy_length _
  linarith [μ.drift_nn d n,mul_le_mul_of_nonneg_left hn hc]

theorem speed_le (h : μ.Exponents d α β γ) (hs : μ.Symmetric) : α ≤ (1+β)/2 := by
  obtain ⟨C,hc,he⟩ := drift_bound d hs
  have ht : α+α ≤ 1+β := by
    apply (h.distance.mul h.distance).compare (PowerAt.nat.mul h.entropy) (B := C) hc
    exact Eventually.of_forall fun n => by linarith [he n]
  linarith

theorem return_lower (h : PowerAt (fun n => (μ.walk n).entropy) β) (hs : μ.Symmetric)
    (hr : ∀ a : ℝ, γ < a → ∀ᶠ n in atTop, μ.evenCost n ≤ growth a n) : β/(1+β) ≤ γ := by
  by_contra! hh
  have hb := h.positive
  have hu : β/(1+β) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [entropy_le_one h]
  obtain ⟨a,hg',ha⟩ := exists_between (max_lt hh (show 0 < β/(1+β) by positivity))
  obtain ⟨hg,hp⟩ := max_lt_iff.mp hg'
  have ha' := ha.trans_le hu
  have he : ∀ᶠ m : ℕ in atTop, μ.cost m ≤ growth a m :=
    (hr a hg).mono fun n hn => (hs.peak_cost n).trans hn
  obtain ⟨C,hc,hb'⟩ := μ.entropy_power hp ha' he
  have hq : 0 < 1-a := by linarith
  have hl : β ≤ a/(1-a) := by
    apply h.compare (growth.power (div_pos hp hq)) (B := 0) hc
    simpa only [add_zero] using hb'
  rw [le_div_iff₀ hq] at hl
  rw [lt_div_iff₀ (by positivity)] at ha
  linarith

theorem necessary (h : μ.Exponents d α β γ) (hs : μ.Symmetric) :
    β ≤ 1 ∧ β ≤ α ∧ α ≤ (1+β)/2 ∧ β/(1+β) ≤ γ ∧ γ ≤ β :=
  ⟨entropy_le_one h.entropy, entropy_le_speed h.entropy h.distance.upper, h.speed_le hs,
    return_lower h.entropy hs h.cost.upper,
    h.cost.of_le h.entropy (μ.cost_entropy hs)⟩

private lemma upper {f : ℕ → ℝ} {a : ℝ}
    (h : (∀ᶠ n in atTop, 0 < f n) ∧
      Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 a)) :
    ∀ p : ℝ, a < p → ∀ᶠ n in atTop, f n ≤ growth p n := by
  intro p hp
  have hn : ∀ᶠ n : ℕ in atTop, 0 < log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
  filter_upwards [h.1,(tendsto_order.mp h.2).2 p hp,hn] with n h1 h2 h3
  exact (log_le_iff_le_exp h1).mp ((div_le_iff₀ h3).mp h2.le)

/-- Of the three limiting exponents only the entropy exponent needs a
positivity hypothesis. The other two are forced to be positive. -/
theorem of_limits (hs : μ.Symmetric) (hb : 0 < β)
    (he : (∀ᶠ n in atTop, 0 < (μ.walk n).entropy) ∧
      Tendsto (fun n : ℕ => log (μ.walk n).entropy / log n) atTop (𝓝 β))
    (hd : (∀ᶠ n in atTop, 0 < μ.drift d n) ∧
      Tendsto (fun n : ℕ => log (μ.drift d n) / log n) atTop (𝓝 α))
    (hr : (∀ᶠ n in atTop, 0 < μ.evenCost n) ∧
      Tendsto (fun n : ℕ => log (μ.evenCost n) / log n) atTop (𝓝 γ)) :
    μ.Exponents d α β γ := by
  have h := (PowerAt.exp_iff (f := fun n => (μ.walk n).entropy) hb).mpr he
  have ha := hb.trans_le (entropy_le_speed h (upper hd))
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) (return_lower h hs (upper hr))
  exact ⟨(PowerAt.exp_iff ha).mpr hd,h,(PowerAt.exp_iff hg).mpr hr⟩

end Exponents

/-- Only the walks in two families of the exponent region are assumed.
All the upper and lower restrictions on general walks are proved here. -/
theorem region
    (equal : ∃ D, ∀ β γ : ℝ, 1/2 ≤ β → β ≤ 1 → β/(1+β) ≤ γ → γ ≤ β →
      Factor D β β γ)
    (speed : ∃ E, ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 →
      Factor E α (speedEntropy α) (speedEntropy α / (1 + speedEntropy α))) :
    ∃ J, ∀ α β γ : ℝ, 1/2 ≤ β →
      (Realized J α β γ ↔ β ≤ 1 ∧ β ≤ α ∧ α ≤ (1+β)/2 ∧ β/(1+β) ≤ γ ∧ γ ≤ β) := by
  obtain ⟨J,hJ⟩ := common_degree equal speed
  refine ⟨J,fun α β γ hβ => ⟨?_,?_⟩⟩
  · rintro ⟨G,iG,d,μ,_,hs,he,_⟩
    exact he.necessary hs.symm
  · rintro ⟨h1,h2,h3,h4,h5⟩
    exact hJ α β γ hβ h1 h2 h3 h4 h5

end RandomWalks.Law
