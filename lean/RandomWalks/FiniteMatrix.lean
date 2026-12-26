import Mathlib.Analysis.Matrix.Spectrum
import RandomWalks.SpectralBridge

open Finset Matrix
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace Carne

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {P : Matrix V V ℝ} {o x : V} {k l n r : ℕ}

/-- The real spectral expansion, with no stochastic assumption. -/
lemma entry_power (hP : P.IsHermitian) (j : ℕ) (a b : V) :
    (P ^ j) a b = ∑ i : V, hP.eigenvectorUnitary.val a i *
      hP.eigenvectorUnitary.val b i * hP.eigenvalues i ^ j := by
  conv_lhs => rw [hP.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
      Pi.pow_apply, RCLike.ofReal_real_eq_id]
  simp only [Function.comp_apply, id_eq]
  ring

/-- The form retaining both diagonal moments, before conditioning. -/
theorem finite_matrix_product (hP : P.IsSymm)
    (hzero : ∀ j < r, (P ^ j) o x = 0)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n) :
    |(P ^ k) o x * (P ^ l) x o| ^ n ≤
      tail k r ^ l * tail l r ^ k *
        (Real.sqrt ((P ^ n) o o) * Real.sqrt ((P ^ n) x x)) ^ n := by
  have hm : P.IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => by rw [star_trivial, hP.apply i j])
  have heq (b : V) (j : ℕ) :
      ∑ i : V, hm.eigenvectorUnitary.val b i ^ 2 * hm.eigenvalues i ^ j =
        (P ^ j) b b := by
    simpa only [pow_two] using (entry_power hm j b b).symm
  have hu (b : V) : ∑ i : V, hm.eigenvectorUnitary.val b i ^ 2 = 1 := by
    simpa [pow_zero, Matrix.one_apply] using heq b 0
  rw [(hP.pow l).apply o x, entry_power hm k o x, entry_power hm l o x,
    ← heq o n, ← heq x n]
  refine diagonal_bound (hu o) (hu x) ?_ hk hl hn he
  intro j hj
  exact (entry_power hm j o x).symm.trans (hzero j hj)

/-- Powers of a symmetric real matrix when the two diagonal moments agree.
For a transition matrix the quotient is a conditional probability. -/
theorem finite_matrix_bridge (hP : P.IsSymm)
    (hzero : ∀ j < r, (P ^ j) o x = 0)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n)
    (hp : 0 < (P ^ n) o o) (hd : (P ^ n) x x = (P ^ n) o o) :
    |(P ^ k) o x * (P ^ l) x o / (P ^ n) o o| ^ n ≤
      tail k r ^ l * tail l r ^ k := by
  have h := finite_matrix_product hP hzero hk hl hn he
  rw [hd, Real.mul_self_sqrt hp.le] at h
  rw [abs_div, abs_of_pos hp, div_pow]
  exact (div_le_iff₀ (pow_pos hp n)).mpr h

/-- Existence of a sequence of exactly j nonzero entries from a to b. -/
def reaches (P : Matrix V V ℝ) : ℕ → V → V → Prop
  | 0, a, b => a = b
  | j+1, a, b => ∃ y, P a y ≠ 0 ∧ reaches P j y b

lemma power_zero_of_no_walk (j : ℕ) (h : ¬reaches P j o x) : (P ^ j) o x = 0 := by
  induction j generalizing o with
  | zero =>
    change o ≠ x at h
    simp [h]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro y _
    by_cases hy : P o y = 0
    · rw [hy, zero_mul]
    rw [ih (o := y) (fun hr => h ⟨y, hy, hr⟩), mul_zero]

/-- A lower bound on graph distance suffices. -/
theorem finite_bridge_of_distance (hP : P.IsSymm)
    (h : ∀ j < r, ¬reaches P j o x)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n)
    (hp : 0 < (P ^ n) o o) (hd : (P ^ n) x x = (P ^ n) o o) :
    |(P ^ k) o x * (P ^ l) x o / (P ^ n) o o| ^ n ≤
      tail k r ^ l * tail l r ^ k :=
  finite_matrix_bridge hP (fun j hj => power_zero_of_no_walk j (h j hj)) hk hl hn he hp hd

/-- Transport by positive diagonal weights, here the square roots of the
reversible masses. -/
def weighted (P : Matrix V V ℝ) (d : V → ℝ) : Matrix V V ℝ :=
  Matrix.of (fun a b => d a * P a b / d b)

lemma weighted_power {d : V → ℝ} (hd : ∀ y, 0 < d y) (j : ℕ) (a b : V) :
    ((weighted P d) ^ j) a b = d a * (P ^ j) a b / d b := by
  induction j generalizing a b with
  | zero =>
    by_cases hab : a = b
    · subst b
      simp [(hd a).ne']
    · simp [hab]
  | succ j ih =>
    rw [pow_succ', pow_succ' P, Matrix.mul_apply, Matrix.mul_apply, mul_sum, sum_div]
    apply sum_congr rfl
    intro y _
    rw [ih]
    change d a * P a y / d y * _ = _
    have hy := (hd y).ne'
    field_simp

/-- For a reversible transition matrix this is the estimate on singleton
endpoints with the exact return-probability correction. -/
theorem finite_reversible_bridge (π : V → ℝ) (hπ : ∀ y, 0 < π y)
    (hr : ∀ a b, π a * P a b = π b * P b a)
    (h : ∀ j < r, ¬reaches P j o x)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n)
    (hp : 0 < (P ^ n) o o) :
    |(P ^ k) o x * (P ^ l) x o / (P ^ n) o o| ^ n ≤
      tail k r ^ l * tail l r ^ k *
      (Real.sqrt ((P ^ n) x x) / Real.sqrt ((P ^ n) o o)) ^ n := by
  let d := fun y => Real.sqrt (π y)
  have hd (y) : 0 < d y := Real.sqrt_pos.mpr (hπ y)
  have hd' (y) : d y ^ 2 = π y := Real.sq_sqrt (hπ y).le
  have hs : (weighted P d).IsSymm := by
    apply Matrix.ext
    intro a b
    change d b * P b a / d a = d a * P a b / d b
    rw [div_eq_div_iff (hd a).ne' (hd b).ne']
    nlinarith only [hr b a, congrArg (· * P b a) (hd' b),
      congrArg (· * P a b) (hd' a)]
  have hz (j) (hj : j < r) : (weighted P d ^ j) o x = 0 := by
    rw [weighted_power hd, power_zero_of_no_walk j (h j hj), mul_zero, zero_div]
  have ha := finite_matrix_product hs hz hk hl hn he
  rw [weighted_power hd, weighted_power hd, weighted_power hd, weighted_power hd] at ha
  have ho := (hd o).ne'
  have hx := (hd x).ne'
  have cross (a b : ℝ) : d o * a / d x * (d x * b / d o) = a*b := by field_simp
  rw [cross, mul_div_cancel_left₀ _ ho, mul_div_cancel_left₀ _ hx] at ha
  rw [abs_div, abs_of_pos hp, div_pow]
  refine (div_le_div_of_nonneg_right ha (pow_pos hp _).le).trans ?_
  rw [mul_div_assoc, ← div_pow]
  have heq : Real.sqrt ((P^n) o o) * Real.sqrt ((P^n) x x) / (P^n) o o =
      Real.sqrt ((P^n) x x) / Real.sqrt ((P^n) o o) := by
    rw [div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne', mul_right_comm,
      Real.mul_self_sqrt hp.le, mul_comm]
  rw [heq]

end Carne
end RandomWalks
