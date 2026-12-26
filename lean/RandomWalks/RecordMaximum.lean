import RandomWalks.IntervalWalk

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace ReversibleChain
open Maxima FiniteDoob

variable {V : Type*} [Fintype V] (c : ReversibleChain V) (h : V → ℝ)

theorem mart_square (n : ℕ) :
    c.expect n (fun x => absHigh (c.mart h x) n ^ 2) ≤ 4*n*c.variance h := by
  apply ((c.fair h n).doob_sq c.weight_nonneg).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.final_second_moment h n) (by norm_num)

theorem drift_square (n : ℕ) :
    c.expect n (fun x => absHigh (fun i => c.drift h (x i)) n ^ 2) ≤
      (n+1:ℕ)*c.variance h := by
  apply (mean_le c.weight_nonneg (fun p : Path V n =>
    absHigh_sq (fun i => c.drift h (state p i)) n)).trans
  rw [show (n+1:ℕ)*c.variance h =
    ∑ _ ∈ range (n+1), c.variance h by rw [sum_const,card_range,nsmul_eq_mul]]
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i hi => c.drift_moment h (Nat.le_of_lt_succ (mem_range.mp hi))

lemma rise_path (x : ℕ → V) (n : ℕ) :
    rise (fun i => h (x i)) n ^ 2 ≤
      absHigh (c.mart h x) n ^ 2 +
      4 * absHigh (c.mart h (fun i => x (n-i))) n ^ 2 +
      4 * absHigh (fun i => c.drift h (x i)) n ^ 2 := by
  let A := absHigh (c.mart h x) n
  let B := absHigh (c.mart h (fun i => x (n-i))) n
  let C := absHigh (fun i => c.drift h (x i)) n
  let R := rise (fun i => h (x i)) n
  have hu : 2*R ≤ A + 2*B + 2*C :=
    two_sums (fun i => h (x i)) (fun i => c.drift h (x i)) n
  have hp : 0 ≤ R := sub_nonneg.mpr (le_high (fun i => h (x i)) (Nat.zero_le n))
  change R^2 ≤ A^2+4*B^2+4*C^2
  linarith only [pow_le_pow_left₀ (by positivity) hu 2,sq_nonneg (A-2*B),
    sq_nonneg (A-2*C),sq_nonneg (2*B-2*C),sq_nonneg A,sq_nonneg B,sq_nonneg C]

theorem rise_square (n : ℕ) :
    c.expect n (fun x => rise (fun i => h (x i)) n ^ 2) ≤
      24*(n+1:ℕ)*c.variance h := by
  have hb := (c.expect_reflect n (fun x => absHigh (c.mart h x) n ^ 2)).trans_le
    (c.mart_square h n)
  have t := c.mart_square h n
  have u := c.drift_square h n
  apply (mean_le c.weight_nonneg (fun p : Path V n => c.rise_path h (state p) n)).trans
  unfold expect at hb t u
  rw [mean_add,mean_add,mean_mul,mean_mul]
  rw [Nat.cast_succ] at u ⊢
  linarith only [t,u,hb,c.variance_nonneg h]

end ReversibleChain

namespace Compression
open Maxima FiniteDoob ReversibleChain

variable {V : Type*} [Fintype V] (c : Compression V)
    {b B C : ℝ} {n : ℕ}

def weighted (b : ℝ) (r : V → ℝ) (j : ℕ) :=
  c.chain.expect (j+1) (fun x => c.alive b x j * r (x (j+1)))

lemma weight_reflect (b : ℝ) (r : V → ℝ) {j : ℕ} (hj : j < n) :
    c.weighted b r j = c.chain.expect n
      (fun x => c.alive b (fun i => x (j+1-i)) j * r (x 0)) := by
  have t : Through (j+1) (fun x => c.alive b (fun i => x (j+1-i)) j * r (x 0)) := by
    intro x y h
    dsimp only
    rw [h 0 (by omega)]
    congr 1
    exact c.alive_prefix b j _ _ (fun i _ => h (j+1-i) (by omega))
  rw [c.chain.expect_prefix t hj,weighted]
  simpa only [tsub_self] using (c.chain.expect_reflect (j+1)
    (fun x => c.alive b x j * r (x (j+1)))).symm

theorem weighted_total (hb : 0 < b) {r : V → ℝ} (hr : ∀ x, 0 ≤ r x) (n : ℕ) :
    b * (∑ j ∈ range n, c.weighted b r j) ≤
      c.chain.expect n (fun x => rise (fun i => c.height (x i)) n * r (x 0)) := by
  rw [sum_congr (s₂ := range n) rfl (fun j hj => c.weight_reflect b r (mem_range.mp hj))]
  unfold ReversibleChain.expect mean
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  let x := state p
  rw [←mul_sum,mul_left_comm,←sum_mul]
  apply mul_le_mul_of_nonneg_left _ (c.chain.weight_nonneg p)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hr _)
  rw [mul_sum,←sum_records]
  refine sum_le_sum fun j _ => ?_
  let y := fun i => x (j+1-i)
  by_cases he : c.alive b y j = 0
  · change b*c.alive b y j ≤ _
    rw [he,mul_zero]
    exact le_max_left _ _
  exact (mul_le_of_le_one_right hb.le (c.alive_bounds b y j).2).trans
    (le_drop (c.alive_below hb y j he).2 (Nat.lt_succ_self j))

theorem weighted_bound (hb : 0 < b) (hB : 0 ≤ B) (hq : ∀ x, ∑ y, c.Q x y ≤ B)
    {r : V → ℝ} (hr : ∀ x, 0 ≤ r x)
    (hc : ((n+1:ℕ):ℝ)^2 * (∑ x, c.f x^2 * (r x)^2) ≤ C^2) :
    (∑ j ∈ range n, c.weighted b r j) ≤ (96*B+C^2)/(b*√(n+1:ℕ)) := by
  have t := c.weighted_total hb hr n
  have u := (c.chain.rise_square c.height n).trans
    (mul_le_mul_of_nonneg_left (c.log_variance hB hq) (by positivity))
  have v : ((n+1:ℕ):ℝ)^2 * c.chain.expect n (fun x => r (x 0)^2) ≤ C^2 := by
    rw [c.chain.stationary (fun z => r z^2) (Nat.zero_le _)]
    exact hc
  let S := √(n+1:ℕ)
  have hs : S^2 = (n+1:ℕ) := sq_sqrt (by positivity)
  have hp : 0 < S := by unfold S; positivity
  have e (a d : ℝ) : (n+1:ℕ)*S*(a*d) ≤ a^2 + (n+1:ℕ)*(((n+1:ℕ):ℝ)^2*d^2) := by
    rw [←hs]
    linarith only [sq_nonneg (a-S^3*d),sq_nonneg a,sq_nonneg (S^3*d)]
  have z := mean_le c.chain.weight_nonneg (fun p : Path V n =>
    e (rise (fun i => c.height (state p i)) n) (r (state p 0)))
  rw [mean_mul,mean_add,mean_mul,mean_mul] at z
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < ((n+1:ℕ):ℝ) by positivity)).mp
  unfold ReversibleChain.expect at t u v
  unfold S at *
  linarith only [z,u,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (n+1)),
    mul_le_mul_of_nonneg_left t (show 0 ≤ (n+1:ℕ)*√(n+1:ℕ) by positivity)]

end Compression

end RandomWalks
