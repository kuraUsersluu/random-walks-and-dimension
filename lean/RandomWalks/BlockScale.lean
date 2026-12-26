import RandomWalks.EndpointCost

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

variable {δ x y n : ℝ}

/-- The block length is rounded up to a power of two. -/
lemma choose_scale (hd : 0 < δ) (hd1 : δ ≤ 1) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    ∃ i : ℕ, 16 + 64*x ≤ δ*((2:ℝ)^i)^2/n ∧
      δ*((2:ℝ)^i)^2/n < 64 + 256*x := by
  have hn' : 0 < n := by linarith
  have hex : ∃ i : ℕ, 16+64*x ≤ δ*((2:ℝ)^i)^2/n := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt ((16+64*x)*n/δ) (by norm_num : (1:ℝ)<2)
    rw [div_lt_iff₀ hd] at hi
    have h := one_le_pow₀ (n := i) (by norm_num : (1:ℝ) ≤ 2)
    refine ⟨i,(le_div_iff₀ hn').mpr ?_⟩
    have hs := mul_le_mul_of_nonneg_right (show (2:ℝ)^i ≤ ((2:ℝ)^i)^2 by nlinarith) hd.le
    linarith
  let i := Nat.find hex
  refine ⟨i,Nat.find_spec hex,?_⟩
  by_cases he : i = 0
  · rw [he,pow_zero,one_pow,mul_one]
    linarith [div_le_self hd.le hn]
  have h : δ*((2:ℝ)^(i-1))^2/n < 16+64*x :=
    lt_of_not_ge (Nat.find_min hex (show i-1 < i by omega))
  have he' : (2:ℝ)^i = 2*(2:ℝ)^(i-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel (show 1 ≤ i by omega),pow_succ']
  rw [he']
  rw [div_lt_iff₀ hn'] at h ⊢
  linarith

lemma short_time (hd : 0 < δ) (hn : 0 < n) (hx : 0 ≤ x)
    (h : n*δ ≤ 64+256*x) : exp (-(256*x)) ≤ 65/(δ*n) := by
  rw [le_div_iff₀ (by positivity),exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (256*x)]

lemma charge (hx : 0 ≤ x) (hy : y ≤ 64+256*x) {q : ℝ} (hq : exp (-y/4) ≤ q) :
    y * exp (-(256*x)) ≤ 2 * exp 48 * q := by
  calc
    _ ≤ 2 * exp (y/2) * exp (-(256*x)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (y/2)]) (exp_pos _).le
    _ ≤ 2 * exp 48 * exp (-y/4) := by
      rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

lemma divisions {m k : ℕ} (hd : 0 < δ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h : 16 + 64*(μ.cost (k*m)^2 / ((↑(k*m : ℕ):ℝ)*δ)) ≤ δ*m^2/(↑(k*m : ℕ):ℝ)) :
    exp (-(δ*m^2/(↑(k*m : ℕ):ℝ))/4) ≤ μ.Q δ m := by
  have hp : 0 < (k:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  rw [Nat.cast_mul, show δ*(m:ℝ)^2/(k*m) = δ*m/k by field_simp] at h ⊢
  have hc : 16*(k:ℝ) ≤ δ*m := by
    rw [←le_div_iff₀ hp]
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  apply μ.block_lower hk hc
  have ht : 64*(μ.cost (k*m)^2 / ((k:ℝ)*m*δ)) ≤ δ*m/k := by linarith
  field_simp at ht
  nlinarith [μ.cost_nonneg (k*m),show 0 < δ*m by positivity]

end RandomWalks.Law
