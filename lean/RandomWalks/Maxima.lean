import RandomWalks.Convolution
import Mathlib.Data.Real.Sqrt

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace Maxima

/-! Deterministic identities for a finite real path. Values of x after n
are immaterial. We use sequences to avoid casts when taking prefixes. -/

def high (x : Seq) : ℕ → ℝ
  | 0 => x 0
  | k+1 => max (high x k) (x (k+1))

lemma high_le {x : Seq} {k : ℕ} {a : ℝ} :
    high x k ≤ a ↔ ∀ i ≤ k, x i ≤ a := by
  induction k with
  | zero => simp [high]
  | succ k ih =>
    rw [high, max_le_iff, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      by_cases e : i = k+1
      · exact e.symm ▸ hk
      exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h _ le_rfl⟩

lemma le_high (x : Seq) {i k : ℕ} (h : i ≤ k) : x i ≤ high x k :=
  high_le.mp le_rfl i h

/-- Maximum displacement from the starting height, including time zero. -/
def rise (x : Seq) (k : ℕ) : ℝ := high x k - x 0

/-- Positive part of the drop from the starting height to the largest
height attained at times 1 through k+1. -/
def drop (x : Seq) (k : ℕ) : ℝ :=
  max 0 (x 0 - high (fun i => x (i+1)) k)

def rev (x : Seq) (k : ℕ) : Seq := fun i => x (k-i)

theorem record (x : Seq) (k : ℕ) :
    rise x (k+1) - rise x k = drop (rev x (k+1)) k := by
  have e : high (fun i => rev x (k+1) (i+1)) k = high x k := by
    apply le_antisymm
    · apply high_le.mpr
      intro i _
      exact le_high x (show k+1-(i+1) ≤ k by omega)
    · apply high_le.mpr
      intro i hi
      have h := le_high (fun j => rev x (k+1) (j+1)) (Nat.sub_le k i)
      change x (k+1-(k-i+1)) ≤ _ at h
      rwa [show k+1-(k-i+1) = i by omega] at h
  rw [rise, rise, drop, e, high, rev, Nat.sub_zero]
  rcases le_total (high x k) (x (k+1)) with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring

theorem sum_records (x : Seq) (n : ℕ) :
    ∑ k ∈ range n, drop (rev x (k+1)) k = rise x n := by
  induction n with
  | zero => simp [rise, high]
  | succ k ih =>
    rw [sum_range_succ, ih, ← record]
    ring

lemma drop_prefix {x y : Seq} {k : ℕ} (h : ∀ i ≤ k+1, x i = y i) :
    drop x k = drop y k := by
  have e : high (fun i => x (i+1)) k = high (fun i => y (i+1)) k := by
    apply le_antisymm
    · apply high_le.mpr
      intro i hi
      change x (i+1) ≤ _
      rw [h (i+1) (by omega)]
      exact le_high (fun j => y (j+1)) hi
    · apply high_le.mpr
      intro i hi
      change y (i+1) ≤ _
      rw [← h (i+1) (by omega)]
      exact le_high (fun j => x (j+1)) hi
  rw [drop, drop, e, h 0 (Nat.zero_le _)]

/-- Strict separation from the initial level at every positive time. -/
def Below (x : Seq) (n : ℕ) (b : ℝ) : Prop :=
  ∀ i < n, x (i+1) ≤ x 0 - b

lemma le_drop {x : Seq} {k n : ℕ} {b : ℝ} (h : Below x n b) (hk : k < n) :
    b ≤ drop x k := by
  have h' : high (fun i => x (i+1)) k ≤ x 0 - b :=
    high_le.mpr fun i hi => h i (hi.trans_lt hk)
  exact le_max_of_le_right (by linarith)

section Weighted

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {X : Ω → Seq} {n : ℕ}

/-- Reversibility in distribution for every prefix. The test function can
only see the indicated prefix. Full paths need not admit a weight-preserving
permutation that reverses a proper prefix. -/
def Reversible (s : Finset Ω) (w : Ω → ℝ) (X : Ω → Seq) (n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ F : Seq → ℝ, (∀ x y : Seq, (∀ i ≤ k, x i = y i) → F x = F y) →
    ∑ a ∈ s, w a * F (rev (X a) k) = ∑ a ∈ s, w a * F (X a)

theorem weighted_record (hr : Reversible s w X n) {k : ℕ} (hk : k < n) :
    ∑ a ∈ s, w a * (rise (X a) (k+1) - rise (X a) k) =
      ∑ a ∈ s, w a * drop (X a) k := by
  simp only [record]
  exact hr (k+1) hk (fun x => drop x k) fun _ _ h => drop_prefix h

theorem weighted_records (hr : Reversible s w X n) :
    ∑ a ∈ s, w a * rise (X a) n =
      ∑ k ∈ range n, ∑ a ∈ s, w a * drop (X a) k := by
  simp_rw [← sum_records, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k hk =>
    hr (k+1) (mem_range.mp hk) (fun x => drop x k) fun _ _ h => drop_prefix h

open scoped Classical in
/-- Unnormalized mass of paths staying at least b below their initial height. -/
def belowMass (s : Finset Ω) (w : Ω → ℝ) (X : Ω → Seq) (n : ℕ) (b : ℝ) : ℝ :=
  ∑ a ∈ s, if Below (X a) n b then w a else 0

theorem record_bound (hr : Reversible s w X n) (hw : ∀ a ∈ s, 0 ≤ w a) (b : ℝ) :
    (n : ℝ) * (b * belowMass s w X n b) ≤ ∑ a ∈ s, w a * rise (X a) n := by
  classical
  have e : (n : ℝ) * (b * belowMass s w X n b) = ∑ _ ∈ range n, b * belowMass s w X n b := by
    simp [nsmul_eq_mul]
  rw [weighted_records hr, e]
  apply sum_le_sum
  intro k hk
  rw [belowMass, mul_sum]
  apply sum_le_sum
  intro a ha
  split
  · rename_i h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_drop h (mem_range.mp hk)) (hw a ha)
  · rw [mul_zero]
    exact mul_nonneg (hw a ha) (le_max_left _ _)

end Weighted

/-- The two compensated sums use the drift at the vertex of departure,
in the corresponding time direction. No probabilistic hypotheses enter
the cancellation identity. -/
def forward (x d : Seq) : Seq :=
  fun k => ∑ i ∈ range k, (x (i+1) - x i - d i)

def backward (x d : Seq) (n : ℕ) : Seq :=
  fun k => ∑ i ∈ range k, (x (n-(i+1)) - x (n-i) - d (n-i))

theorem cancel (x d : Seq) {n k : ℕ} (hk : k ≤ n) :
    forward x d k - (backward x d n n - backward x d n (n-k)) =
      2 * (x k - x 0) + d k - d 0 := by
  induction k with
  | zero => simp [forward]
  | succ k ih =>
    have e : backward x d n (n-k) = backward x d n (n-(k+1)) +
        (x k - x (k+1) - d (k+1)) := by
      unfold backward
      rw [show n-k = (n-(k+1))+1 by omega, sum_range_succ]
      rw [show n-(n-(k+1)+1) = k by omega, show n-(n-(k+1)) = k+1 by omega]
    have f : forward x d (k+1) = forward x d k + (x (k+1) - x k - d k) := by
      unfold forward
      rw [sum_range_succ]
    linarith only [ih (by omega), e, f]

def absHigh (x : Seq) (k : ℕ) : ℝ := high (fun i => |x i|) k

lemma le_absHigh (x : Seq) {i k : ℕ} (h : i ≤ k) : x i ≤ absHigh x k :=
  (le_abs_self _).trans (le_high (fun j => |x j|) h)

lemma neg_le_absHigh (x : Seq) {i k : ℕ} (h : i ≤ k) : -x i ≤ absHigh x k :=
  (neg_le_abs _).trans (le_high (fun j => |x j|) h)

/-- The deterministic estimate accounting for the constants in the
two-martingale argument. -/
theorem two_sums (x d : Seq) (n : ℕ) :
    2 * rise x n ≤ absHigh (forward x d) n +
      2 * absHigh (backward x d n) n + 2 * absHigh d n := by
  rw [rise]
  suffices high x n ≤ x 0 + (absHigh (forward x d) n +
      2 * absHigh (backward x d n) n + 2 * absHigh d n) / 2 by linarith
  apply high_le.mpr
  intro k hk
  linarith only [cancel x d hk, le_absHigh (forward x d) hk,
    neg_le_absHigh (backward x d n) (le_refl n),
    le_absHigh (backward x d n) (Nat.sub_le n k), neg_le_absHigh d hk,
    le_absHigh d (Nat.zero_le n)]

section Weighted

variable {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} {X d : Ω → Seq} {n : ℕ}

/-- The two expected martingale maxima and the expected maximum drift are
inputs. This step needs neither a probability normalization nor a filtration. -/
theorem below_bound (hr : Reversible s w X n) (hw : ∀ a ∈ s, 0 ≤ w a)
    {A B D : ℝ}
    (hA : ∑ a ∈ s, w a * absHigh (forward (X a) (d a)) n ≤ A)
    (hB : ∑ a ∈ s, w a * absHigh (backward (X a) (d a) n) n ≤ B)
    (hD : ∑ a ∈ s, w a * absHigh (d a) n ≤ D)
    (b : ℝ) :
    2 * (n : ℝ) * b * belowMass s w X n b ≤ A + 2 * B + 2 * D := by
  have h := sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (two_sums (X a) (d a) n) (hw a ha)
  simp_rw [mul_add, mul_left_comm (w _) (2 : ℝ), sum_add_distrib, ← mul_sum] at h
  linarith only [h, hA, hB, hD, record_bound hr hw b]

theorem five_sigma (hr : Reversible s w X n) (hw : ∀ a ∈ s, 0 ≤ w a)
    {σ b : ℝ} (hσ : 0 ≤ σ) (hb : 0 < b) (hn : 0 < n)
    (hA : ∑ a ∈ s, w a * absHigh (forward (X a) (d a)) n ≤ 2 * σ * √n)
    (hB : ∑ a ∈ s, w a * absHigh (backward (X a) (d a) n) n ≤ 2 * σ * √n)
    (hD : ∑ a ∈ s, w a * absHigh (d a) n ≤ σ * √((n : ℝ)+1)) :
    belowMass s w X n b ≤ 5 * σ / (b * √n) := by
  have hs : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : √((n : ℝ) + 1) ≤ 2 * √n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hc := mul_le_mul_of_nonneg_left hx hσ
  have h := below_bound hr hw hA hB hD b
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < √(n : ℝ) by positivity)
  rw [mul_assoc (belowMass s w X n b), mul_assoc b, Real.mul_self_sqrt (by positivity)]
  linarith only [h, hc]

end Weighted

/-- Counting starts of descending intervals, allowing the drop to depend
on the starting time. Only the last selected drop can escape the range. -/
theorem marked_drops (x h : Seq) (s : Finset ℕ) {L U K : ℝ} (hK : 0 ≤ K)
    (hLU : L ≤ U) (hlo : ∀ i ∈ s, L ≤ x i) (hhi : ∀ i ∈ s, x i ≤ U)
    (hcap : ∀ i ∈ s, h i ≤ K)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i < j → x j ≤ x i - h i) :
    ∑ i ∈ s, h i ≤ U - L + K := by
  induction s using Finset.induction_on_min generalizing U with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (sub_nonneg.mpr hLU) hK
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h' => (lt_irrefl a) (ha a h')
    have hin : ∀ i ∈ s, i ∈ insert a s := fun i hi => mem_insert_of_mem hi
    have he := hhi a (mem_insert_self _ _)
    have hu : ∀ i ∈ s, x i ≤ x a - h a :=
      fun i hi => hgap a (mem_insert_self _ _) i (hin i hi) (ha i hi)
    rw [sum_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [sum_empty]
      linarith only [hcap a (mem_insert_self _ _), hLU]
    have h' := ih ((hlo i (hin i hi)).trans (hu i hi))
      (fun i hi => hlo i (hin i hi)) hu (fun i hi => hcap i (hin i hi))
      (fun i hi j hj => hgap i (hin i hi) j (hin j hj))
    linarith only [he, h']

/-- Fixed-threshold version for starts t in [0,n) whose path stays below
x t - b for the next n steps. -/
theorem count_starts (x : Seq) {n : ℕ} {s : Finset ℕ} {b : ℝ} (hb : 0 < b)
    (hs : ∀ t ∈ s, t < n)
    (h : ∀ t ∈ s, ∀ j, t < j → j ≤ t+n → x j ≤ x t - b) :
    (s.card : ℝ) ≤ 1 + 2 * absHigh (fun i => x i - x 0) n / b := by
  let M := absHigh (fun i => x i - x 0) n
  have hM : 0 ≤ M := by
    simpa [M] using le_absHigh (fun i => x i - x 0) (Nat.zero_le n)
  have hlo : ∀ t ∈ s, x 0 - M ≤ x t := by
    intro t ht
    have h' : -(x t - x 0) ≤ M := neg_le_absHigh (fun i => x i - x 0) (hs t ht).le
    linarith
  have hhi : ∀ t ∈ s, x t ≤ x 0 + M := by
    intro t ht
    have h' : x t - x 0 ≤ M := le_absHigh (fun i => x i - x 0) (hs t ht).le
    linarith
  have h' := marked_drops x (fun _ => b) s hb.le (by linarith : x 0 - M ≤ x 0 + M)
    hlo hhi (fun _ _ => le_rfl) (fun i hi j hj hij => h i hi j hij (by have := hs j hj; omega))
  rw [sum_const, nsmul_eq_mul] at h'
  change (s.card : ℝ) ≤ 1 + 2 * M / b
  rw [← sub_le_iff_le_add', le_div_iff₀ hb]
  linarith only [h']

end Maxima
end RandomWalks
