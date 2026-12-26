import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Filter Finset
open scoped BigOperators Topology
noncomputable section

/-! Finite convolution on nonnegative integer times.
All coefficients are real, so no infinite-series rearrangement is needed. -/

namespace RandomWalks

abbrev Seq := ℕ → ℝ

def conv (a b : Seq) : Seq :=
  fun n => ∑ i ∈ range (n + 1), a i * b (n - i)

def unitMass (i : ℕ) : ℝ := if i = 0 then 1 else 0

def cumul (a : Seq) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), a i

def weighted (a : Seq) : Seq := fun n => (n : ℝ) * a n

theorem conv_comm (a b : Seq) : conv a b = conv b a := by
  funext n
  unfold conv
  rw [← sum_range_reflect (fun i => a i * b (n - i)) (n + 1)]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  simp only [Nat.add_one_sub_one, Nat.sub_sub_self (by omega : k ≤ n), mul_comm]

/-- Read the same finite triangle along diagonals and along rows. -/
theorem sum_triangle (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), ∑ i ∈ range (k + 1), F i (k - i) =
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1), F i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => F i (n + 1 - i)),
        sum_range_succ (fun i => ∑ j ∈ range (n + 1 - i + 1), F i j)]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show n + 1 - i = n - i + 1 by omega, sum_range_succ (F i) (n - i + 1)]
    · simp

theorem conv_assoc (a b c : Seq) : conv (conv a b) c = conv a (conv b c) := by
  funext n
  unfold conv
  simp only [sum_mul, mul_sum]
  refine Eq.trans ?_ ((sum_triangle (fun i j => a i * (b j * c (n - (i + j)))) n).trans ?_)
  · apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [mul_assoc, Nat.add_sub_of_le (by omega : i ≤ k)]
  · simp only [Nat.sub_sub]

@[simp] theorem unitMass_conv (a : Seq) : conv unitMass a = a := by
  funext n
  simp [conv, unitMass, ite_mul]

@[simp] theorem conv_unitMass (a : Seq) : conv a unitMass = a := by
  rw [conv_comm, unitMass_conv]

theorem conv_add (a b c : Seq) : conv a (b + c) = conv a b + conv a c := by
  funext n
  simp [conv, mul_add, sum_add_distrib]

theorem conv_sub (a b c : Seq) : conv a (b - c) = conv a b - conv a c := by
  funext n
  simp [conv, mul_sub, sum_sub_distrib]

theorem sub_conv (a b c : Seq) : conv (a - b) c = conv a c - conv b c := by
  funext n
  simp [conv, sub_mul, sum_sub_distrib]

theorem conv_ones (a : Seq) : conv a (fun _ => 1) = cumul a := by
  funext n
  simp [conv, cumul]

theorem weighted_add (a b : Seq) : weighted (a + b) = weighted a + weighted b := by
  funext n
  simp [weighted, mul_add]

@[simp] theorem weighted_unitMass : weighted unitMass = 0 := by
  funext n
  by_cases hn : n = 0 <;> simp [weighted, unitMass, hn]

/-- The coefficient form of the product rule for z d/dz. -/
theorem weighted_conv (a b : Seq) :
    weighted (conv a b) = conv (weighted a) b + conv a (weighted b) := by
  funext n
  simp only [weighted, conv, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.cast_sub (by omega : i ≤ n)]
  ring

theorem cumul_mono {a : Seq} (ha : ∀ i, 0 ≤ a i) : Monotone (cumul a) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
    (fun k _ _ => ha k)

theorem cumul_nonneg {a : Seq} (ha : ∀ i, 0 ≤ a i) (n : ℕ) : 0 ≤ cumul a n :=
  sum_nonneg (fun i _ => ha i)

theorem cumul_limit {a : Seq} {A : ℝ} (h : HasSum a A) :
    Tendsto (cumul a) atTop (𝓝 A) :=
  h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem cumul_le {a : Seq} {A : ℝ} (ha : ∀ i, 0 ≤ a i) (h : HasSum a A) (n : ℕ) :
    cumul a n ≤ A := by
  simpa only [h.tsum_eq] using h.summable.sum_le_tsum (range (n + 1)) (fun i _ => ha i)

theorem cumul_conv (a b : Seq) : cumul (conv a b) = conv a (cumul b) := by
  rw [← conv_ones, conv_assoc, conv_ones]

/-- Diagonal and square cutoffs for a nonnegative Cauchy product. -/
theorem conv_sandwich {a b : Seq} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    cumul (conv a b) n ≤ cumul a n * cumul b n ∧
    cumul a n * cumul b n ≤ cumul (conv a b) (n + n) := by
  rw [cumul_conv]
  change (∑ i ∈ range (n + 1), a i * cumul b (n - i)) ≤
      (∑ i ∈ range (n + 1), a i) * cumul b n ∧
    (∑ i ∈ range (n + 1), a i) * cumul b n ≤
      ∑ i ∈ range (n + n + 1), a i * cumul b (n + n - i)
  rw [sum_mul]
  constructor
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cumul_mono hb (Nat.sub_le n i)) (ha i)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : n + 1 ≤ n + n + 1))
      (fun i _ _ => mul_nonneg (ha i) (cumul_nonneg hb (n + n - i))))
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_left (cumul_mono hb (by omega)) (ha i)

end RandomWalks
