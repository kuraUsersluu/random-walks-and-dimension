import RandomWalks.ObservationVariance

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (f : G → Y) {b δ : ℝ}

lemma rare (h0 : 0 ≤ b) (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    (hd : 0 < δ) (J : ℕ) (he : ∀ j < J, δ ≤ average μ f (2^j)) :
    δ^2 * (∑ j ∈ range J, μ.Q δ (2^j)) ≤ 8*b^2 + 16*b + 8*δ := by
  have hp (j : ℕ) : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have ht := suffix_sum (T := 1) one_pos J
  simp only [if_pos (hp _),div_one] at ht
  calc
    _ ≤ ∑ j ∈ range J, (4 * variance μ f (2^j) + 4*δ*(1/(2:ℝ)^j)) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [←mul_div_assoc,mul_one]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        small_variance μ f hd (show 0 < (2:ℕ)^j by positivity) (he j (mem_range.mp hj))
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith [variance_sum μ f h0 hb J,mul_le_mul_of_nonneg_left ht hd.le]

/-- Information in any observation of a finitely supported step.
The constant b concerns the observation alone. -/
theorem finite (h0 : 0 ≤ b) (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (N : ℕ) (he : δ ≤ average μ f N)
    (J : ℕ) (hJ : ∀ j < J, (2:ℕ)^j ≤ N) :
    (∑ j ∈ range J, exp (-(256*(μ.cost (2^j)^2/((2:ℝ)^j*δ))))) ≤
      (130*δ + 32*exp 48*(b^2+2*b+δ))/δ^2 := by
  have h (j : ℕ) (hj : j < J) : δ ≤ average μ f (2^j) := by
    have hm : 1 ≤ (2:ℕ)^j := show 0 < (2:ℕ)^j by positivity
    exact he.trans (average_anti μ f hm (hm.trans (hJ j hj)) (hJ j hj))
  have hq := rare μ f h0 hb hd J h
  have hg := μ.grouping hd hd1 (T := 1) one_pos J
  have hp (j : ℕ) : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hp' (j : ℕ) : (1:ℝ) ≤ ((2:ℝ)^j)^2 := one_le_pow₀ (hp j)
  simp only [if_pos (hp _),if_pos (hp' _),mul_one,term,Nat.cast_pow,Nat.cast_ofNat] at hg
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hg (sq_nonneg δ))
  rw [mul_add,show δ^2 * (130/δ) = 130*δ by field_simp]
  linarith [mul_le_mul_of_nonneg_left hq (exp_pos 48).le]

end RandomWalks.Law.Observation
