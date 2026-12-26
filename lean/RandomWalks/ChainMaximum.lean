import RandomWalks.FinitePaths

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace ReversibleChain
open FiniteDoob Maxima

/-!
The maximum estimate for the finite path measure of a stationary
reversible Markov chain. All conditional expectations are identities
against arbitrary tests of the observed history.
-/

variable {V : Type*} [Fintype V] (c : ReversibleChain V) (h : V → ℝ) {n i : ℕ}

/-- Expected squared height increment under the stationary edge law. -/
def variance : ℝ :=
  ∑ u, c.π u * ∑ v, c.K u v * (h v - h u)^2

def drift (u : V) : ℝ := ∑ v, c.K u v * (h v - h u)

def centered (u v : V) : ℝ := h v - h u - c.drift h u

lemma variance_nonneg : 0 ≤ c.variance h :=
  sum_nonneg fun u _ => mul_nonneg (c.π_nonneg u)
    (sum_nonneg fun v _ => mul_nonneg (c.K_nonneg u v) (sq_nonneg _))

lemma centered_zero (u : V) : ∑ v, c.K u v * c.centered h u v = 0 := by
  simp only [centered, mul_sub (c.K u _) (h _ - h u) _, sum_sub_distrib,
    ← sum_mul, c.K_total, one_mul, drift, sub_self]

theorem centered_test {G : (ℕ → V) → ℝ} (hG : Through i G) (hi : i < n) :
    c.expect n (fun x => G x * c.centered h (x i) (x (i+1))) = 0 := by
  rw [c.conditional hG hi]
  simp only [centered_zero, mul_zero, expect, mean, sum_const_zero]

/-- The same conditional identity in the reverse filtration. -/
theorem reverse_centered_test {G : (ℕ → V) → ℝ} (hG : Through i G) (hi : i < n) :
    c.expect n (fun x => G (fun j => x (n-j)) *
      c.centered h (x (n-i)) (x (n-(i+1)))) = 0 :=
  (c.expect_reflect n (fun x => G x * c.centered h (x i) (x (i+1)))).trans
    (c.centered_test h hG hi)

lemma edge_moment (hi : i < n) :
    c.expect n (fun x => (h (x (i+1)) - h (x i))^2) = c.variance h := by
  have h1 : Through i (fun _ : ℕ → V => 1) := fun _ _ _ => rfl
  have he := c.conditional h1 hi (fun u v => (h v - h u)^2)
  simp only [one_mul] at he
  exact he.trans (c.stationary (fun u => ∑ v, c.K u v * (h v - h u)^2) (le_refl i))

lemma drift_moment (hi : i ≤ n) :
    c.expect n (fun x => c.drift h (x i)^2) ≤ c.variance h := by
  rw [c.stationary (fun u => c.drift h u ^ 2) hi]
  apply sum_le_sum
  intro u _
  exact mul_le_mul_of_nonneg_left
    (sq_mean_le (c.K_nonneg u) (c.K_total u) (fun v => h v - h u)) (c.π_nonneg u)

/-- Orthogonal decomposition of the height increment at each time. -/
lemma variance_split (hi : i < n) :
    c.expect n (fun x => c.centered h (x i) (x (i+1)) ^ 2) +
      c.expect n (fun x => c.drift h (x i) ^ 2) = c.variance h := by
  have hd : Through i (fun x => c.drift h (x i)) :=
    fun x y he => congrArg (c.drift h) (he i le_rfl)
  have hz := c.centered_test h hd hi
  have he : c.expect n (fun x => (h (x (i+1)) - h (x i))^2) =
      c.expect n (fun x => c.centered h (x i) (x (i+1))^2 + c.drift h (x i)^2 +
        2 * (c.drift h (x i) * c.centered h (x i) (x (i+1)))) := by
    apply mean_congr
    intro p
    dsimp [centered]
    ring
  rw [c.edge_moment h hi] at he
  unfold expect at he hz ⊢
  rw [mean_add, mean_add, mean_mul, hz, mul_zero, add_zero] at he
  exact he.symm

lemma centered_moment (hi : i < n) :
    c.expect n (fun x => c.centered h (x i) (x (i+1)) ^ 2) ≤ c.variance h := by
  rw [← c.variance_split h hi]
  exact le_add_of_nonneg_right (mean_nonneg c.weight_nonneg fun _ => sq_nonneg _)

/-- The compensated sum along the observed path. -/
def mart (x : ℕ → V) : Seq :=
  forward (fun i => h (x i)) (fun i => c.drift h (x i))

lemma mart_zero (x : ℕ → V) : c.mart h x 0 = 0 := by simp [mart, forward]

lemma mart_step (x : ℕ → V) (i : ℕ) :
    c.mart h x (i+1) - c.mart h x i = c.centered h (x i) (x (i+1)) := by
  unfold mart forward
  rw [sum_range_succ, add_sub_cancel_left]
  rfl

lemma mart_through {G : Seq → ℝ} (hG : Through i G) :
    Through i (fun x => G (c.mart h x)) := by
  intro x y hxy
  apply hG
  intro j hj
  unfold mart forward
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [hxy k (by omega), hxy (k+1) (by omega)]

theorem fair (n : ℕ) :
    Fair c.weight (fun p : Path V n => c.mart h (state p)) n := by
  intro i hi G hG
  simp only [mart_step]
  exact c.centered_test h (c.mart_through h hG) hi

theorem reverse_fair (n : ℕ) :
    Fair c.weight (fun p : Path V n => c.mart h (fun j => state p (n-j))) n := by
  intro i hi G hG
  simp only [mart_step]
  exact c.reverse_centered_test h (c.mart_through h hG) hi

lemma mart_moment (hi : i < n) :
    c.expect n (fun x => (c.mart h x (i+1) - c.mart h x i)^2) ≤ c.variance h := by
  simp only [mart_step]
  exact c.centered_moment h hi

theorem final_second_moment (n : ℕ) :
    c.expect n (fun x => c.mart h x n ^ 2) ≤ (n : ℝ) * c.variance h :=
  (c.fair h n).second_moment (fun p => c.mart_zero h (state p))
    (fun _ hi => c.mart_moment h hi)

theorem mart_bound (n : ℕ) :
    c.expect n (fun x => absHigh (c.mart h x) n) ≤ 2 * √(c.variance h) * √n := by
  apply (c.fair h n).maximal c.weight_nonneg (c.total n)
    (fun p => c.mart_zero h (state p)) (Real.sqrt_nonneg _)
  intro i hi
  rw [Real.sq_sqrt (c.variance_nonneg h)]
  exact c.mart_moment h hi

theorem reverse_bound (n : ℕ) :
    c.expect n (fun x => absHigh (c.mart h (fun i => x (n-i))) n) ≤
      2 * √(c.variance h) * √n :=
  (c.expect_reflect n (fun x => absHigh (c.mart h x) n)).trans_le (c.mart_bound h n)

theorem drift_bound (n : ℕ) :
    c.expect n (fun x => absHigh (fun i => c.drift h (x i)) n) ≤
      √(c.variance h) * √((n : ℝ)+1) := by
  apply expected_max (X := fun p : Path V n => fun i => c.drift h (state p i))
    c.weight_nonneg (c.total n) (Real.sqrt_nonneg _)
  intro i hi
  rw [Real.sq_sqrt (c.variance_nonneg h)]
  exact c.drift_moment h hi

/-- The probability of remaining b or more below the initial height at
every time 1 through n, using the actual Markov path weights. -/
def below (n : ℕ) (b : ℝ) : ℝ :=
  belowMass univ c.weight (fun p : Path V n => fun i => h (state p i)) n b

/-- Running maximum inequality for a finite reversible chain started from
its stationary law. The only data besides the chain are the observable,
a positive threshold and a positive time. -/
theorem maximum {b : ℝ} (hb : 0 < b) (hn : 0 < n) :
    c.below h n b ≤ 5 * √(c.variance h) / (b * √n) :=
  five_sigma (d := fun p : Path V n => fun i => c.drift h (state p i))
    (c.reversible h n) (fun p _ => c.weight_nonneg p) (Real.sqrt_nonneg _) hb hn
    (c.mart_bound h n) (c.reverse_bound h n) (c.drift_bound h n)

end ReversibleChain
end RandomWalks
