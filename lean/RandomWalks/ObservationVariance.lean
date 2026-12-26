import RandomWalks.ObservationMoments

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (f : G → Y) {b δ : ℝ}

/-- The information lost between successive dyadic scales pays
for the variance of the positive part, up to a summable error. -/
theorem variance_step (h0 : 0 ≤ b)
    (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) :
    moment μ f (2*n) ≤ moment μ f n - variance μ f n / 2 + b/n := by
  let D := fun p q => exp (score (observed μ f) (n+n) (p++q) -
        (score (observed μ f) n p + score (observed μ f) n q))
  rw [two_mul,←independent μ f n]
  unfold moment
  rw [path_append]
  calc
    _ ≤ μ.pathAvg n (fun p => μ.pathAvg n (fun q =>
        ((pos μ f n p+pos μ f n q)/2)^2 + b/n * D p q)) :=
      path_mono μ fun _ hp => path_mono μ fun _ hq => moment_compare μ f h0 hb hn hp hq
    _ ≤ _ := by
      simp only [path_add,path_smul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
        (likelihood_blocks μ f n n))

lemma first_moment (h0 : 0 ≤ b)
    (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b) :
    moment μ f 1 ≤ b^2 :=
  path_le μ fun _ hp => pow_le_pow_left₀ (le_max_right _ _)
    (max_le (Z_le μ f hb le_rfl hp) h0) 2

theorem variance_sum (h0 : 0 ≤ b)
    (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b) (J : ℕ) :
    (∑ j ∈ range J, variance μ f (2^j)) ≤ 2*b^2 + 4*b := by
  have he (k : ℕ) : (∑ j ∈ range k, variance μ f (2^j)) +
      2*moment μ f (2^k) ≤ 2*b^2 + 4*b - 4*b/(2:ℝ)^k := by
    induction k with
    | zero => simp only [range_zero,sum_empty,pow_zero,div_one]; linarith [first_moment μ f h0 hb]
    | succ k ih =>
      have h := variance_step μ f h0 hb (show 0 < (2:ℕ)^k by positivity)
      rw [Nat.cast_pow,Nat.cast_ofNat] at h
      rw [sum_range_succ,pow_succ',pow_succ (2:ℝ) k]
      rw [show 4*b/((2:ℝ)^k*2) = 2*(b/2^k) by ring]
      rw [show 4*b/(2:ℝ)^k = 4*(b/2^k) by ring] at ih
      linarith
  have hn : 0 ≤ moment μ f (2^J) := le_path μ fun _ _ => sq_nonneg _
  linarith [he J, show 0 ≤ 4*b/(2:ℝ)^J by positivity]

theorem variance_total (h0 : 0 ≤ b)
    (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b) :
    Summable (fun j : ℕ => variance μ f (2^j)) ∧
      ∑' j : ℕ, variance μ f (2^j) ≤ 2*b^2 + 4*b := by
  have hs : Summable (fun j : ℕ => variance μ f (2^j)) :=
    summable_of_sum_range_le (fun _ => le_path μ fun _ _ => sq_nonneg _)
      (variance_sum μ f h0 hb)
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat
    (Eventually.of_forall (variance_sum μ f h0 hb))⟩

lemma low_event (hd : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (he : δ ≤ average μ f n)
    (p : List G) :
    δ^2 * μ.small δ n p.prod ≤
      4*(pos μ f n p - μ.pathAvg n (pos μ f n))^2 +
      (4*δ/n)*exp (score (observed μ f) n p - (μ.walk n).info p.prod) := by
  unfold small
  split
  next h =>
    rw [mul_one]
    rcases le_or_gt (pos μ f n p) (δ/2) with hs|hs
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have ht : δ ≤ 2 * (μ.pathAvg n (pos μ f n)-pos μ f n p) :=
        by linarith [pos_mean μ f n]
      linarith [pow_le_pow_left₀ hd.le ht 2]
    · apply le_add_of_nonneg_of_le (by positivity)
      have hp : δ/2 < Z μ f n p := (lt_max_iff.mp hs).resolve_right (by linarith)
      rw [Z,lt_div_iff₀ (by positivity)] at hp
      have ht : δ/4*n ≤ exp (score (observed μ f) n p - (μ.walk n).info p.prod) := by
        linarith [add_one_le_exp (score (observed μ f) n p - (μ.walk n).info p.prod)]
      apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*δ/n))
      exact le_of_eq (by field_simp)
  next => rw [mul_zero]; positivity

lemma small_variance (hd : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (he : δ ≤ average μ f n) :
    δ^2 * μ.Q δ n ≤ 4 * variance μ f n + 4*δ/n := by
  rw [Q,←path_product,←path_smul]
  apply le_trans (path_mono μ (fun p _ => low_event μ f hd hn he p))
  rw [path_add,path_smul,path_smul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    (likelihood_cost μ f n))

end RandomWalks.Law.Observation
