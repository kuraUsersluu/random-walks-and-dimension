import RandomWalks.InformationGain

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

variable {b δ : ℝ}

lemma dyadic_bound (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hb : ∀ x ∈ μ.supp, μ.info x ≤ b)
    (J : ℕ) (he : ∀ j < J, δ ≤ μ.rate (2^j)) :
    δ^2 * (∑ j ∈ range J, μ.term δ (2^j)) ≤ 130*δ + 128*exp 48*b^2 := by
  have h := μ.grouping hd hd1 (T := 1) one_pos J
  have hp (j : ℕ) : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hp' (j : ℕ) : (1:ℝ) ≤ ((2:ℝ)^j)^2 := one_le_pow₀ (hp j)
  simp only [if_pos (hp _), if_pos (hp' _),mul_one] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg δ))
  have hh := mul_le_mul_of_nonneg_left (μ.rare hd hb J he) (exp_pos 48).le
  rw [mul_add,show δ^2 * (130/δ) = 130*δ by field_simp]
  linarith

/-- The finite-time inequality for full observation of a finitely
supported increment. The information threshold is the mean information
over times 1 through N, equivalently the endpoint entropy divided by N. -/
theorem information (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hb : ∀ x ∈ μ.supp, μ.info x ≤ b) (N : ℕ)
    (he : δ ≤ (μ.walk N).entropy/N)
    (J : ℕ) (hJ : ∀ j < J, (2:ℕ)^j ≤ N) :
    (∑ j ∈ range J, exp (-(256*(μ.cost (2^j)^2/((2:ℝ)^j*δ))))) ≤
      (130*δ + 128*exp 48*b^2)/δ^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h (j : ℕ) (hj : j < J) : δ ≤ μ.rate (2^j) := by
    have hm : 1 ≤ (2:ℕ)^j := show 0 < (2:ℕ)^j by positivity
    exact he.trans (μ.rate_anti hm (hm.trans (hJ j hj)) (hJ j hj))
  simpa only [term,Nat.cast_pow,Nat.cast_ofNat] using μ.dyadic_bound hd hd1 hb J h

/-- Divergence at every positive exponential weight. -/
def Divergent : Prop :=
  ∀ C : ℝ, 0 < C →
    ¬Summable (fun j : ℕ => exp (-(C*(μ.cost (2^j)^2/(2:ℝ)^j))))

lemma small_rate (h : μ.Divergent) (hd : 0 < δ) : ∃ n : ℕ, 1 ≤ n ∧ μ.rate n < δ := by
  by_contra! he
  obtain ⟨b,_,hb⟩ := μ.entropy_bdd
  let d := min δ 1
  have hp : 0 < d := lt_min hd one_pos
  apply h (256/d) (by positivity)
  apply summable_of_sum_range_le (c := (130*d + 128*exp 48*b^2)/d^2)
      (fun i => (exp_pos _).le)
  intro J
  have hJ (j : ℕ) (hj : j < J) : (2:ℕ)^j ≤ 2^J :=
    pow_le_pow_right₀ (by norm_num) hj.le
  have hi := μ.information hp (min_le_right _ _) hb (2^J)
    ((min_le_left _ _).trans (he _ (show 0 < (2:ℕ)^J by positivity))) J hJ
  apply le_trans _ hi
  apply sum_le_sum
  intro j _
  exact le_of_eq (congrArg exp (by field_simp))

theorem rate_zero (h : μ.Divergent) : Tendsto μ.rate atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun n => hc.trans_le (div_nonneg (entropy_nonneg _) (by positivity))
  · intro δ hd
    obtain ⟨n,hn,he⟩ := μ.small_rate h hd
    exact (eventually_ge_atTop n).mono fun m hm =>
      (μ.rate_anti hn (hn.trans hm) hm).trans_lt he

end RandomWalks.Law
