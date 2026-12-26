import RandomWalks.SmallInformation

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

open scoped Classical

/-- The most likely endpoint may be chosen from the finite support. -/
def peak (n : ℕ) : G :=
  (exists_max_image (μ.walk n).supp (μ.walk n).w (μ.walk n).nonempty).choose

def cost (n : ℕ) := (μ.walk n).info (μ.peak n)

lemma peak_mem (n : ℕ) : μ.peak n ∈ (μ.walk n).supp :=
  (exists_max_image (μ.walk n).supp (μ.walk n).w (μ.walk n).nonempty).choose_spec.1

lemma cost_eq (n : ℕ) : exp (-μ.cost n) = (μ.walk n).w (μ.peak n) := by
  unfold cost info
  rw [neg_neg, exp_log ((μ.walk n).pos _ (μ.peak_mem n))]

lemma peak_bound (n : ℕ) (x : G) : (μ.walk n).w x ≤ exp (-μ.cost n) := by
  rw [μ.cost_eq]
  by_cases hx : x ∈ (μ.walk n).supp
  · exact (exists_max_image (μ.walk n).supp (μ.walk n).w
      (μ.walk n).nonempty).choose_spec.2 x hx
  · rw [(μ.walk n).off x hx]
    exact (μ.walk n).nonneg _

lemma cost_nonneg (n : ℕ) : 0 ≤ μ.cost n :=
  (μ.walk n).info_nonneg (μ.peak_mem n)

lemma block_peak (δ : ℝ) (m k : ℕ) :
    exp (-μ.cost (k*m)) ≤ μ.Q δ m ^ k + k * exp (-(δ*m/4)) := by
  rw [μ.cost_eq]
  exact μ.block _ _ _ _

lemma block_lower {δ : ℝ} {m k : ℕ} (hk : 1 ≤ k) (hc : 16*k ≤ δ*m)
    (ha : 8*μ.cost (k*m) ≤ δ*m) :
    exp (-(δ*m/k)/4) ≤ μ.Q δ m := by
  by_contra! h
  have hq := pow_le_pow_left₀ (μ.Q_nonneg δ m) h.le k
  have hk' : 0 < (k:ℝ) := by positivity
  rw [←exp_nat_mul, show k * (-(δ*m/k)/4) = -(δ*m/4) by field_simp] at hq
  have hl : exp (δ*m/4 - μ.cost (k*m)) ≤ k + 1 := by
    rw [sub_eq_add_neg,add_comm,←sub_neg_eq_add,exp_sub,div_le_iff₀ (exp_pos _)]
    linarith [μ.block_peak δ m k]
  have := add_one_le_exp (δ*m/4 - μ.cost (k*m))
  linarith

end RandomWalks.Law
