import RandomWalks.InformationVariance

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

def small (δ : ℝ) (n : ℕ) (x : G) : ℝ :=
  if (μ.walk n).info x ≤ δ*n/4 then 1 else 0
def Q (δ : ℝ) (n : ℕ) := (μ.walk n).avg (μ.small δ n)

lemma small_nonneg (δ : ℝ) (n : ℕ) (x : G) : 0 ≤ μ.small δ n x := by
  unfold small
  split <;> norm_num

lemma Q_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ μ.Q δ n :=
  (μ.walk n).le_avg fun x _ => μ.small_nonneg _ _ x

lemma small_variance {δ : ℝ} (hd : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (he : δ ≤ μ.rate n) : δ^2 * μ.Q δ n ≤ 16 * μ.variance n := by
  unfold Q variance
  rw [←avg_smul,←avg_smul]
  refine avg_mono _ fun x _ => ?_
  unfold small
  split
  next h =>
    have hA : μ.A n x ≤ δ/4 := by
      rw [A,div_le_iff₀ (by positivity)]
      linarith
    have ht : δ ≤ 4*(μ.rate n - μ.A n x) := by linarith
    nlinarith [pow_le_pow_left₀ hd.le ht 2]
  next => rw [mul_zero]; positivity

lemma rare {δ b : ℝ} (hd : 0 < δ) (hb : ∀ x ∈ μ.supp, μ.info x ≤ b)
    (J : ℕ) (he : ∀ j < J, δ ≤ μ.rate (2^j)) :
    δ^2 * ∑ j ∈ range J, μ.Q δ (2^j) ≤ 32 * b^2 := by
  calc
    _ ≤ 16 * ∑ j ∈ range J, μ.variance (2^j) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun j hj => μ.small_variance hd (show 0 < (2:ℕ)^j by positivity)
        (he j (mem_range.mp hj))
    _ ≤ _ := by linarith [μ.variance_bound hb J,μ.moment_nonneg (2^J)]

lemma shift_weight (ν : Law G) (g : G) :
    ∑ x ∈ μ.supp, ν.w (x⁻¹*g) ≤ 1 := by
  classical
  have h := ν.weigh (μ.supp.image (fun x => x⁻¹*g))
  rwa [sum_image (fun _ _ _ _ he => inv_injective (mul_right_cancel he))] at h

lemma small_weight (δ : ℝ) (n : ℕ) {x : G} (hx : x ∈ (μ.walk n).supp) :
    (μ.walk n).w x ≤ (μ.walk n).w x * μ.small δ n x + exp (-(δ*n/4)) := by
  unfold small
  split
  next => rw [mul_one]; exact le_add_of_nonneg_right (exp_pos _).le
  next h =>
    rw [mul_zero,zero_add,←log_le_iff_le_exp ((μ.walk n).pos _ hx)]
    unfold info at h
    linarith

/-- The endpoint fixes the missing factor of a product. -/
lemma step_block (δ : ℝ) (m n : ℕ) (g : G) {c : ℝ} (h : ∀ z, (μ.walk n).w z ≤ c) :
    (μ.walk (m+n)).w g ≤ μ.Q δ m * c + exp (-(δ*m/4)) := by
  rw [blocks,prod_w,avg]
  calc
    _ ≤ ∑ x ∈ (μ.walk m).supp, ((μ.walk m).w x * μ.small δ m x * c +
        exp (-(δ*m/4)) * (μ.walk n).w (x⁻¹*g)) := by
      refine sum_le_sum fun x hx => ?_
      have h0 := (μ.walk m).nonneg x
      have h1 := μ.small_nonneg δ m x
      have h2 := (μ.walk n).nonneg (x⁻¹*g)
      apply le_trans (mul_le_mul_of_nonneg_right (μ.small_weight δ m hx) h2)
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h _) (mul_nonneg h0 h1)) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←mul_sum]
      exact add_le_add le_rfl (mul_le_of_le_one_right (exp_pos _).le
        ((μ.walk m).shift_weight (μ.walk n) g))

theorem block (δ : ℝ) (m k : ℕ) (g : G) :
    (μ.walk (k*m)).w g ≤ μ.Q δ m ^ k + k * exp (-(δ*m/4)) := by
  induction k generalizing g with
  | zero => simpa using (μ.walk 0).le_one g
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Nat.cast_succ, pow_succ']
    apply (μ.step_block δ m (k*m) g ih).trans
    have hq : μ.Q δ m ≤ 1 := by
      apply avg_le
      intro x _
      unfold small
      split <;> norm_num
    have h := mul_le_of_le_one_left (by positivity : 0 ≤ (k:ℝ)*exp (-(δ*m/4))) hq
    linarith

end RandomWalks.Law
