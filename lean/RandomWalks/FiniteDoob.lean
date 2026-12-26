import RandomWalks.Maxima

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace FiniteDoob
open Maxima

/-!
A finite weighted version of Doob's L² inequality. The proof uses the
potential 2m|x|−m², where m is the running maximum of the absolute value.
-/

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Seq} {n : ℕ}

def mean (w f : Ω → ℝ) : ℝ := ∑ a, w a * f a

lemma mean_congr {f g : Ω → ℝ} (h : ∀ a, f a = g a) :
    mean w f = mean w g := by rw [funext h]

lemma mean_le (hw : ∀ a, 0 ≤ w a) {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) :
    mean w f ≤ mean w g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

lemma mean_nonneg (hw : ∀ a, 0 ≤ w a) {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ mean w f :=
  sum_nonneg fun a _ => mul_nonneg (hw a) (h a)

lemma mean_const (hw : ∑ a, w a = 1) (c : ℝ) : mean w (fun _ => c) = c := by
  rw [mean, ← sum_mul, hw, one_mul]

lemma mean_mul (w : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    mean w (fun a => c * f a) = c * mean w f := by
  simp_rw [mean, mul_sum, mul_left_comm (w _) c]

lemma mean_add (w f g : Ω → ℝ) :
    mean w (fun a => f a + g a) = mean w f + mean w g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_sub (w f g : Ω → ℝ) :
    mean w (fun a => f a - g a) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma sq_mean_le (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (f : Ω → ℝ) :
    mean w f ^ 2 ≤ mean w (fun a => f a ^ 2) := by
  have h : 0 ≤ mean w (fun a => f a ^ 2 - (2 * mean w f) * f a + mean w f ^ 2) := by
    apply mean_nonneg hw
    intro a
    nlinarith only [sq_nonneg (f a - mean w f)]
  rw [mean_add, mean_sub, mean_mul, mean_const h1] at h
  linarith only [h]

lemma mean_le_of_sq (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : mean w (fun a => f a ^ 2) ≤ C ^ 2) :
    mean w f ≤ C := by
  have h' := (sq_mean_le hw h1 f).trans h
  by_contra! he
  nlinarith

/-- A test is determined by the coordinates through k. -/
def Through {α : Type*} (k : ℕ) (G : (ℕ → α) → ℝ) : Prop :=
  ∀ x y, (∀ i ≤ k, x i = y i) → G x = G y

lemma absHigh_through (k : ℕ) : Through k (fun x => absHigh x k) := by
  intro x y h
  unfold absHigh
  apply le_antisymm
  · apply high_le.mpr
    intro i hi
    change |x i| ≤ _
    rw [h i hi]
    exact le_high (fun j => |y j|) hi
  · apply high_le.mpr
    intro i hi
    change |y i| ≤ _
    rw [← h i hi]
    exact le_high (fun j => |x j|) hi

/-- Finite filtration formulation of zero conditional mean increments. -/
def Fair (w : Ω → ℝ) (X : Ω → Seq) (n : ℕ) : Prop :=
  ∀ i < n, ∀ G : Seq → ℝ, Through i G →
    mean w (fun a => G (X a) * (X a (i+1) - X a i)) = 0

lemma Fair.second_moment (h : Fair w X n) (h0 : ∀ a, X a 0 = 0) {v : ℝ}
    (hv : ∀ i < n, mean w (fun a => (X a (i+1) - X a i)^2) ≤ v) :
    mean w (fun a => X a n ^ 2) ≤ (n : ℝ) * v := by
  have H (k : ℕ) (hk : k ≤ n) : mean w (fun a => X a k ^ 2) ≤ (k : ℝ) * v := by
    induction k with
    | zero => simp [mean, h0]
    | succ k ih =>
      have hz := h k hk (fun x => x k) (fun _ _ he => he _ le_rfl)
      have he : mean w (fun a => X a (k+1) ^ 2) =
          mean w (fun a => X a k ^ 2 + 2 * (X a k * (X a (k+1) - X a k)) +
            (X a (k+1) - X a k)^2) := by
        apply mean_congr
        intro a
        ring
      rw [he, mean_add, mean_add, mean_mul, hz, Nat.cast_succ]
      linarith only [ih (by omega), hv k hk]
  exact H n le_rfl

def potential (x : Seq) (i : ℕ) : ℝ :=
  2 * absHigh x i * |x i| - absHigh x i ^ 2

def slope (x : Seq) (i : ℕ) : ℝ :=
  if 0 ≤ x i then 2 * absHigh x i else -(2 * absHigh x i)

lemma slope_through (i : ℕ) : Through i (fun x => slope x i) := by
  intro x y h
  have hm : absHigh x i = absHigh y i := absHigh_through i _ _ h
  change slope x i = slope y i
  simp only [slope, h i le_rfl, hm]

lemma potential_step (x : Seq) (i : ℕ) :
    potential x i + slope x i * (x (i+1) - x i) ≤ potential x (i+1) := by
  have h0 : 0 ≤ 2 * absHigh x i := mul_nonneg (by norm_num)
    ((abs_nonneg (x i)).trans (le_high (fun j => |x j|) (le_refl i)))
  have he : 2 * absHigh x i * |x (i+1)| - absHigh x i ^ 2 ≤ potential x (i+1) := by
    have hh : absHigh x (i+1) = max (absHigh x i) |x (i+1)| := by
      rw [absHigh, high, absHigh]
    rw [potential, hh]
    rcases max_choice (absHigh x i) |x (i+1)| with e | e
    · rw [e]
    · rw [e]
      nlinarith only [sq_nonneg (absHigh x i - |x (i+1)|)]
  refine le_trans ?_ he
  rw [potential, slope]
  split
  · rename_i hi
    rw [abs_of_nonneg hi]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (x (i+1))) h0]
  · rename_i hi
    rw [abs_of_neg (not_le.mp hi)]
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (x (i+1))) h0]

/-- Doob's inequality for the absolute maximum on a finite weighted space.
This bound does not require the total weight to be one. -/
theorem Fair.doob_sq (h : Fair w X n) (hw : ∀ a, 0 ≤ w a) :
    mean w (fun a => absHigh (X a) n ^ 2) ≤ 4 * mean w (fun a => X a n ^ 2) := by
  have hpos (k : ℕ) (hk : k ≤ n) : 0 ≤ mean w (fun a => potential (X a) k) := by
    induction k with
    | zero =>
      apply mean_nonneg hw
      intro a
      rw [potential, absHigh, high]
      nlinarith only [sq_nonneg |X a 0|]
    | succ k ih =>
      have hs := mean_le hw (fun a => potential_step (X a) k)
      rw [mean_add, h k hk _ (slope_through k), add_zero] at hs
      exact (ih (by omega)).trans hs
  have ht (a : Ω) : absHigh (X a) n ^ 2 + 2 * potential (X a) n ≤ 4 * X a n ^ 2 := by
    rw [potential, ← sq_abs (X a n)]
    nlinarith only [sq_nonneg (2 * |X a n| - absHigh (X a) n)]
  have hm := mean_le hw ht
  rw [mean_add, mean_mul, mean_mul] at hm
  linarith only [hm, hpos n le_rfl]

theorem Fair.maximal (h : Fair w X n) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h0 : ∀ a, X a 0 = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : ∀ i < n, mean w (fun a => (X a (i+1) - X a i)^2) ≤ σ^2) :
    mean w (fun a => absHigh (X a) n) ≤ 2 * σ * √n := by
  apply mean_le_of_sq hw h1 (by positivity)
  refine (h.doob_sq hw).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h.second_moment h0 hv]

lemma absHigh_sq (x : Seq) (n : ℕ) :
    absHigh x n ^ 2 ≤ ∑ i ∈ range (n+1), x i ^ 2 := by
  induction n with
  | zero => simp [absHigh, high]
  | succ n ih =>
    have hh : absHigh x (n+1) = max (absHigh x n) |x (n+1)| := by
      rw [absHigh, high, absHigh]
    rw [hh, sum_range_succ]
    rcases max_choice (absHigh x n) |x (n+1)| with e | e
    · rw [e]
      exact ih.trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [e, sq_abs]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- The drift term needs only a separate second moment bound at each time. -/
theorem expected_max (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    {σ : ℝ} (hσ : 0 ≤ σ) (hv : ∀ i ≤ n, mean w (fun a => X a i ^ 2) ≤ σ^2) :
    mean w (fun a => absHigh (X a) n) ≤ σ * √((n : ℝ)+1) := by
  apply mean_le_of_sq hw h1 (by positivity)
  refine (mean_le hw fun a => absHigh_sq (X a) n).trans ?_
  calc
    _ = ∑ i ∈ range (n+1), mean w (fun a => X a i ^ 2) := by
        simp only [mean, mul_sum]
        rw [sum_comm]
    _ ≤ ∑ _ ∈ range (n+1), σ^2 := by
        exact sum_le_sum fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = (σ * √((n : ℝ)+1))^2 := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_pow, Real.sq_sqrt (by positivity), mul_comm]

end FiniteDoob
end RandomWalks
