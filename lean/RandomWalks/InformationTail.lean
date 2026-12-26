import RandomWalks.EndpointCost

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Concentration of a long product bounds the information of one block. -/
variable {G : Type*} [Group G] (μ : Law G)

def capped (M : Law G) (t : ℝ) := M.avg (fun x => min (M.info x) t)

omit [Group G] in
lemma capped_eq {t : ℝ} (ht : ∀ x ∈ μ.supp, μ.info x ≤ t) :
    μ.capped t = μ.entropy :=
  μ.avg_congr fun x hx => min_eq_left (ht x hx)

omit [Group G] in
lemma capped_le (t : ℝ) : μ.capped t ≤ t :=
  μ.avg_le fun _ _ => min_le_right _ _

lemma capped_diff {n : ℕ} {δ t : ℝ} (hd : 0 ≤ δ*n/4) :
    (μ.walk n).capped t - (μ.walk n).capped (δ*n/4) ≤ t * (1-μ.Q δ n) := by
  unfold capped Q
  rw [←avg_sub, ←(μ.walk n).avg_const 1,←avg_sub,←avg_smul]
  refine avg_mono _ fun x hx => ?_
  unfold small
  split
  next h =>
    rw [min_eq_left h,sub_self,mul_zero]
    exact sub_nonpos.mpr (min_le_left _ _)
  next h =>
    rw [min_eq_right (not_le.mp h).le,sub_zero,mul_one]
    exact (sub_le_self _ hd).trans (min_le_right _ _)

/-- The probability of block information greater than 3A is at most
2A/k when the largest atom at time kn has mass at least exp(-A). -/
theorem block_tail {n k : ℕ} {A δ : ℝ} (hk : 0 < k) (ha : 1 ≤ A)
    (hl : log k ≤ A) (hc : μ.cost (k*n) ≤ A) (hv : δ*n/4 = 3*A) :
    1 - μ.Q δ n ≤ 2*A/k := by
  have hk' : (0:ℝ) < k := by positivity
  have hu : (k:ℝ) * exp (-(δ*n/4)) ≤ exp (-(2*A)) := by
    rw [hv]
    apply (mul_le_mul_of_nonneg_right ((log_le_iff_le_exp hk').mp hl) (exp_pos _).le).trans
    rw [←exp_add, show A + -(3*A) = -(2*A) by ring]
  have he : 2 * exp (-(2*A)) ≤ exp (-μ.cost (k*n)) := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp A by linarith [add_one_le_exp A])
      (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith
  have hb : exp (-(2*A)) ≤ μ.Q δ n ^ k := by
    linarith [μ.block_peak δ n k]
  have h1 : exp (-(2*A/k)) ≤ μ.Q δ n := by
    rw [←pow_le_pow_iff_left₀ (exp_pos _).le (μ.Q_nonneg δ n) hk.ne',
      ←exp_nat_mul,show (k:ℝ) * -(2*A/k) = -(2*A) by field_simp]
    exact hb
  linarith [add_one_le_exp (-(2*A/k))]

lemma capped_step {n k : ℕ} {A t : ℝ} (hn : 0 < n) (hk : 0 < k) (ha : 1 ≤ A)
    (hl : log k ≤ A) (hc : μ.cost (k*n) ≤ A) (ht : 0 ≤ t) :
    (μ.walk n).capped t - (μ.walk n).capped (3*A) ≤ t * (2*A/k) := by
  have hv : (12*A/n)*(n:ℝ)/4 = 3*A := by
    have h : (0:ℝ) < n := by positivity
    field_simp
    ring
  have hu := μ.capped_diff (n := n) (δ := 12*A/n) (t := t) (by rw [hv]; linarith)
  rw [hv] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (μ.block_tail hk ha hl hc hv) ht)

end RandomWalks.Law
