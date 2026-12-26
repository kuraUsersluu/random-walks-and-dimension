import RandomWalks.ChainMaximum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks

open scoped Classical in
/-- Powers of a kernel on a finite set, expanded at the first step. -/
def steps {V : Type*} [Fintype V] (Q : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => ∑ z, Q x z * steps Q n z y

lemma steps_nonneg {V : Type*} [Fintype V] {Q : V → V → ℝ}
    (h : ∀ x y, 0 ≤ Q x y) (n : ℕ) (x y : V) : 0 ≤ steps Q n x y := by
  induction n generalizing x with
  | zero => rw [steps]; split <;> norm_num
  | succ n ih =>
    rw [steps]
    exact sum_nonneg fun z _ => mul_nonneg (h x z) (ih z)

/-- Data of a nonnegative symmetric finite compression with a normalized
positive eigenvector. The upper and lower bounds on the eigenvalue are
the only spectral assumptions in this construction. -/
structure Compression (V : Type*) [Fintype V] where
  Q : V → V → ℝ
  f : V → ℝ
  lam : ℝ
  nonneg : ∀ x y, 0 ≤ Q x y
  symm : ∀ x y, Q x y = Q y x
  pos : ∀ x, 0 < f x
  norm : ∑ x, f x ^ 2 = 1
  half : 1 / 2 ≤ lam
  le_one : lam ≤ 1
  eigen : ∀ x, ∑ y, Q x y * f y = lam * f x

namespace Compression
variable {V : Type*} [Fintype V] (c : Compression V)

lemma lam_pos : 0 < c.lam := lt_of_lt_of_le (by norm_num) c.half

def K (x y : V) : ℝ := c.Q x y * c.f y / (c.lam * c.f x)

lemma K_nonneg (x y : V) : 0 ≤ c.K x y :=
  div_nonneg (mul_nonneg (c.nonneg x y) (c.pos y).le)
    (mul_nonneg c.lam_pos.le (c.pos x).le)

lemma K_total (x : V) : ∑ y, c.K x y = 1 := by
  simp only [K, div_eq_mul_inv, ← sum_mul, c.eigen, mul_inv_cancel₀ (mul_pos c.lam_pos (c.pos x)).ne']

lemma edge_weight (x y : V) :
    c.f x ^ 2 * c.K x y = c.Q x y * c.f x * c.f y / c.lam := by
  have hx := c.pos x
  have hl := c.lam_pos
  rw [K]
  field_simp

def chain : ReversibleChain V where
  π x := c.f x ^ 2
  K := c.K
  π_nonneg x := sq_nonneg _
  π_total := c.norm
  K_nonneg := c.K_nonneg
  K_total := c.K_total
  balance x y := by rw [edge_weight, edge_weight, c.symm x y]; ring

theorem similarity (n : ℕ) (x y : V) :
    c.lam ^ n * c.f x * steps c.K n x y = steps c.Q n x y * c.f y := by
  induction n generalizing x with
  | zero =>
    rw [steps, steps]
    split
    · rename_i e
      simp [e]
    · simp
  | succ n ih =>
    rw [steps, steps, mul_sum, sum_mul]
    apply sum_congr rfl
    intro z _
    rw [mul_assoc (c.Q x z), ← ih z, K, pow_succ]
    have hl := c.lam_pos
    have hx := c.pos x
    field_simp

theorem diagonal (n : ℕ) (x : V) :
    c.lam ^ n * steps c.K n x x = steps c.Q n x x := by
  apply mul_right_cancel₀ (c.pos x).ne'
  rw [mul_right_comm]
  exact c.similarity n x x

lemma eigen_power (n : ℕ) (x : V) :
    ∑ y, steps c.Q n x y * c.f y = c.lam ^ n * c.f x := by
  classical
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    simp_rw [steps, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, ih, mul_left_comm (c.Q x _) (c.lam ^ n), ← mul_sum, c.eigen]
    ring

/-- Data read from the ambient powers on the vertices of a compression.
H i is the restriction of the full i-step matrix. The final condition says
that a missing edge of weight s or more would cost at least s² on the
two-step diagonal. -/
structure Ambient (a : Seq) (s b B : ℝ) where
  H : ℕ → V → V → ℝ
  zero : ∀ x y, steps c.Q 0 x y ≤ H 0 x y
  extend : ∀ n x y, (∑ z, c.Q x z * H n z y) ≤ H (n+1) x y
  diag : ∀ n x, H n x x = a n
  bound : ∀ n x y, H n x y ≤ a n
  quad : ∀ n, (∑ x, c.f x * ∑ y, H n x y * c.f y) ≤ 1
  rows : ∀ x, ∑ y, c.Q x y ≤ B
  heavy : ∀ x, a 2 - steps c.Q 2 x x < s^2 →
    Real.exp (2*b) ≤ ∑ y with s ≤ c.Q x y, c.Q x y

namespace Ambient

variable {c} {a : Seq} {s b B : ℝ} (A : c.Ambient a s b B)
include A

theorem dominated (n : ℕ) (x y : V) : steps c.Q n x y ≤ A.H n x y := by
  induction n generalizing x with
  | zero => exact A.zero _ _
  | succ n ih =>
    rw [steps]
    exact (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z)
      (c.nonneg x z)).trans (A.extend n x y)

theorem entry (n : ℕ) (x y : V) : steps c.Q n x y ≤ a n :=
  (A.dominated n x y).trans (A.bound n x y)

theorem loss (n : ℕ) :
    ∑ x, c.f x ^ 2 * (a n - steps c.Q n x x) ≤ 1 - c.lam^n := by
  have h (x : V) :
      c.f x ^ 2 * (a n - steps c.Q n x x) ≤
        c.f x * (∑ y, A.H n x y * c.f y) - c.lam ^ n * c.f x ^ 2 := by
    have hg (y : V) : 0 ≤ A.H n x y * c.f y - steps c.Q n x y * c.f y :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (A.dominated n x y) (c.pos y).le)
    have ht := single_le_sum (fun y _ => hg y) (mem_univ x)
    rw [A.diag, sum_sub_distrib, c.eigen_power] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (c.pos x).le]
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, c.norm, mul_one]
  exact sub_le_sub (A.quad n) le_rfl
end Ambient

end Compression
end RandomWalks
