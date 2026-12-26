import RandomWalks.LawEntropy

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

def rate (n : ℕ) := (μ.walk n).entropy / n
def A (n : ℕ) (x : G) := (μ.walk n).info x / n
def moment (n : ℕ) := (μ.walk n).avg (fun x => μ.A n x ^ 2)
def variance (n : ℕ) := (μ.walk n).avg (fun x => (μ.A n x - μ.rate n)^2)

lemma mean (n : ℕ) : (μ.walk n).avg (μ.A n) = μ.rate n := by
  unfold A rate entropy
  rw [avg_div]

lemma moment_nonneg (n : ℕ) : 0 ≤ μ.moment n :=
  (μ.walk n).le_avg fun _ _ => sq_nonneg _

lemma variance_eq (n : ℕ) : μ.variance n = μ.moment n - μ.rate n ^ 2 := by
  unfold variance moment
  simp only [sub_sq, avg_add, avg_sub, avg_const, avg_mul, avg_smul, mean]
  ring

lemma independent (n : ℕ) :
    (μ.walk n).avg (fun x => (μ.walk n).avg
      (fun y => ((μ.A n x + μ.A n y)/2)^2)) =
    μ.moment n - μ.variance n / 2 := by
  rw [variance_eq]
  unfold moment
  simp only [div_pow, add_sq, avg_div, avg_add, avg_const, avg_smul, avg_mul, mean]
  ring

lemma double_A {n : ℕ} (hn : 1 ≤ n) {x y : G}
    (hx : x ∈ (μ.walk n).supp) (hy : y ∈ (μ.walk n).supp) :
    μ.A (2*n) (x*y) ^ 2 ≤ ((μ.A n x + μ.A n y)/2)^2 := by
  have h : x*y ∈ (μ.walk (2*n)).supp := by
    rw [two_mul,blocks]
    exact pair_mem _ _ hx hy
  have h0 : 0 ≤ μ.A (2*n) (x*y) := div_nonneg ((μ.walk _).info_nonneg h) (by positivity)
  apply pow_le_pow_left₀ h0 _ 2
  unfold A
  rw [two_mul,blocks,Nat.cast_add,←add_div]
  have he := (μ.walk n).prod_info (μ.walk n) hx hy
  have hpos : 0 < (n:ℝ) := by positivity
  field_simp
  linarith

/-- Pointwise information subadditivity eliminates the likelihood error
when the entire increment is observed. -/
theorem variance_step {n : ℕ} (hn : 1 ≤ n) :
    μ.moment (2*n) ≤ μ.moment n - μ.variance n / 2 := by
  rw [←μ.independent]
  have e : μ.walk (2*n) = (μ.walk n).prod (μ.walk n) := by rw [two_mul,blocks]
  unfold moment
  rw [e,prod_avg]
  exact avg_mono _ fun _ hx => avg_mono _ fun _ hy => μ.double_A hn hx hy

lemma first_moment {b : ℝ} (hb : ∀ x ∈ μ.supp, μ.info x ≤ b) :
    μ.moment 1 ≤ b^2 := by
  unfold moment A
  rw [walk_one]
  simp only [Nat.cast_one,div_one]
  exact μ.avg_le fun x hx => pow_le_pow_left₀ (μ.info_nonneg hx) (hb x hx) 2

theorem variance_bound {b : ℝ} (hb : ∀ x ∈ μ.supp, μ.info x ≤ b) (J : ℕ) :
    (∑ j ∈ range J, μ.variance (2^j)) + 2 * μ.moment (2^J) ≤ 2 * b^2 := by
  induction J with
  | zero => simpa using mul_le_mul_of_nonneg_left (μ.first_moment hb) (by norm_num : (0:ℝ) ≤ 2)
  | succ J ih =>
    rw [sum_range_succ,pow_succ']
    linarith [μ.variance_step (show 0 < (2:ℕ)^J by positivity)]

end RandomWalks.Law
