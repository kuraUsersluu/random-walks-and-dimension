import RandomWalks.Convolution
import Mathlib.Data.Real.Sqrt

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace ReturnTail

/-!
A contraction on a finite horizon. No summability, spectral hypothesis
or global recurrence of the sequence is assumed at this stage.
-/

/-- A variable integer cutoff may be used at each step. In particular the
right hand side is allowed to contain T n itself when the cutoff equals n. -/
theorem contract {T : Seq} {N : ℕ} {β C : ℝ}
    (hβ : 0 < β) (hβ' : β < 1)
    (hT : ∀ i, 1 ≤ i → i ≤ N → 0 ≤ T i)
    (step : ∀ i, 1 ≤ i → i ≤ N → ∃ j : ℕ, β * i ≤ j ∧ j ≤ N ∧
      T i ≤ C / √i + β * T j)
    {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    √n * T n ≤ C / (1 - √β) := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (Icc 1 N) (fun k => √k * T k)
    ⟨n, mem_Icc.mpr ⟨hn, hnN⟩⟩
  obtain ⟨hi, hiN⟩ := mem_Icc.mp hi
  obtain ⟨j, hij, hjN, hs⟩ := step i hi hiN
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hj : 0 < (j : ℝ) := lt_of_lt_of_le (by positivity) hij
  have hj' : 1 ≤ j := by exact_mod_cast hj
  have hc : √β * √i ≤ √j := by
    rw [← Real.sqrt_mul hβ.le]
    exact Real.sqrt_le_sqrt hij
  have h : √i * T i ≤ C + √β * (√i * T i) := by
    calc
      _ ≤ √i * (C / √i + β * T j) :=
          mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = C + √β * ((√β * √i) * T j) := by
          rw [mul_add, mul_div_cancel₀ _ (by positivity : √(i : ℝ) ≠ 0)]
          rw [← mul_assoc (√β), ← mul_assoc (√β), Real.mul_self_sqrt hβ.le]
          ring
      _ ≤ C + √β * (√j * T j) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hc (hT j hj' hjN)) (Real.sqrt_nonneg _))
      _ ≤ C + √β * (√i * T i) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hmax j (mem_Icc.mpr ⟨hj', hjN⟩)) (Real.sqrt_nonneg _))
  refine (hmax n (mem_Icc.mpr ⟨hn, hnN⟩)).trans ?_
  have hb : √β < 1 := by simpa using Real.sqrt_lt_sqrt hβ.le hβ'
  rw [le_div_iff₀ (sub_pos.mpr hb)]
  linarith only [h]

/-- Sum of coefficients at times n through N, inclusive. -/
def late (a : Seq) (n N : ℕ) : ℝ := ∑ i ∈ Ico n (N+1), a i

lemma late_nonneg {a : Seq} (ha : ∀ i, 0 ≤ a i) (n N : ℕ) :
    0 ≤ late a n N := sum_nonneg fun i _ => ha i

lemma split {a : Seq} {n N : ℕ} (hn : n ≤ N+1) :
    (∑ i ∈ range n, a i) + late a n N = cumul a N :=
  sum_range_add_sum_Ico a hn

/-- The exact recurrence, with U_N on the right and the ceiling cutoff.
It can be checked independently for each finite horizon. -/
def Recurrence (a : Seq) (N : ℕ) (β C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    late a n N ≤ C / √n * cumul a N + β * late a ⌈β * n⌉₊ N

variable {a : Seq} {β C D : ℝ} {N n : ℕ}

theorem relative_bound (ha : ∀ i, 0 ≤ a i) (hβ : 0 < β) (hβ' : β < 1)
    (h : Recurrence a N β C) (hn : 1 ≤ n) (hnN : n ≤ N) :
    √n * late a n N ≤ C / (1 - √β) * cumul a N := by
  rw [div_mul_eq_mul_div]
  refine contract (T := fun i => late a i N) hβ hβ'
    (fun i _ _ => late_nonneg ha i N) ?_ hn hnN
  intro i hi hiN
  refine ⟨⌈β * i⌉₊, Nat.le_ceil _, ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    exact (mul_le_of_le_one_left (by positivity) hβ'.le).trans (by exact_mod_cast hiN)
  · rw [← div_mul_eq_mul_div]
    exact h i hi hiN

lemma initial_bound (ha' : ∀ i, a i ≤ 1) (m : ℕ) :
    ∑ i ∈ range m, a i ≤ (m : ℝ) := by
  simpa using sum_le_sum (s := range m) (f := a) (g := fun _ => (1 : ℝ))
    (fun i _ => ha' i)

/-- Absorb at the single cutoff m. The tails at smaller lags are not used. -/
theorem absorb (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmD : 2 * D ≤ √m)
    (h : m ≤ N → √m * late a m N ≤ D * cumul a N) :
    cumul a N ≤ 2 * m := by
  by_cases hmN : m ≤ N
  · have h0 : 0 ≤ cumul a N := sum_nonneg fun i _ => ha i
    have hp : 0 < √(m : ℝ) := by positivity
    have he : 2 * late a m N ≤ cumul a N := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [h hmN, mul_le_mul_of_nonneg_right hmD h0]
    linarith only [he, split (a := a) (show m ≤ N+1 by omega), initial_bound ha' m]
  · have hl : ((N+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show N+1 ≤ m by omega)
    exact (initial_bound ha' (N+1)).trans (hl.trans (by linarith only [Nat.cast_nonneg (α := ℝ) m]))

theorem total_bound (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1) (h : Recurrence a N β C)
    {m : ℕ} (hm : 0 < m) (hmC : 2 * (C / (1 - √β)) ≤ √m) :
    cumul a N ≤ 2 * m :=
  absorb ha ha' hm hmC (fun hmN => relative_bound ha hβ hβ' h hm hmN)

theorem late_bound (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1)
    (hβ : 0 < β) (hβ' : β < 1) (hC : 0 ≤ C)
    (h : Recurrence a N β C) {m : ℕ} (hm : 0 < m)
    (hmC : 2 * (C / (1 - √β)) ≤ √m) (hn : 1 ≤ n) (hnN : n ≤ N) :
    √n * late a n N ≤ C / (1 - √β) * (2 * m) := by
  have hb : √β < 1 := by simpa using Real.sqrt_lt_sqrt hβ.le hβ'
  exact (relative_bound ha hβ hβ' h hn hnN).trans
    (mul_le_mul_of_nonneg_left (total_bound ha ha' hβ hβ' h hm hmC)
      (div_nonneg hC (sub_nonneg.mpr hb.le)))

/-- Infinite tail via bounds uniform in the finite endpoint. -/
theorem infinite_tail (ha : ∀ i, 0 ≤ a i) (hD : 0 ≤ D) (hn : 1 ≤ n)
    (h : ∀ N ≥ n, √n * late a n N ≤ D) :
    ∑' i : ℕ, a (n+i) ≤ D / √n := by
  apply Real.tsum_le_of_sum_range_le (fun i => ha (n+i))
  intro k
  cases k with
  | zero => simpa using div_nonneg hD (Real.sqrt_nonneg (n : ℝ))
  | succ k =>
    have ht := h (n+k) (Nat.le_add_right n k)
    rw [late, sum_Ico_eq_sum_range, show n+k+1-n = k+1 by omega] at ht
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact ht

/-- A uniform bound on the full sums gives actual summability. -/
theorem summable (ha : ∀ i, 0 ≤ a i) (hD : 0 ≤ D) (h : ∀ N, cumul a N ≤ D) :
    Summable a := by
  apply summable_of_sum_range_le ha (c := D)
  intro n
  cases n with
  | zero => simpa using hD
  | succ n => exact h n

/-- The last half of the finite sum yields the pointwise exponent 3/2.
The expression n * √n avoids real power conventions at zero. -/
theorem pointwise (ha : ∀ i, 0 ≤ a i) (hmono : Antitone a) (hn : 1 ≤ n)
    (h : ∀ k, 1 ≤ k → k ≤ n → √k * late a k n ≤ D) :
    (n : ℝ) * √n * a n ≤ 4 * D := by
  let m := (n+1) / 2
  have hm : 1 ≤ m := by unfold m; omega
  have hmn : m ≤ n := by unfold m; omega
  have hcard : (n : ℝ) ≤ 2 * ((Ico m (n+1)).card : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast (show n ≤ 2 * (n+1-m) by unfold m; omega)
  have hlen : (n : ℝ) ≤ 4 * m := by
    exact_mod_cast (show n ≤ 4 * m by unfold m; omega)
  have hr : √(n : ℝ) ≤ 2 * √m := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hlen]
  have hs : ((Ico m (n+1)).card : ℝ) * a n ≤ late a m n := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => hmono (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
  calc
    _ ≤ (2 * ((Ico m (n+1)).card : ℝ)) * (2 * √m) * a n :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcard hr (by positivity) (by positivity)) (ha n)
    _ = 4 * (√m * (((Ico m (n+1)).card : ℝ) * a n)) := by ring
    _ ≤ 4 * (√m * late a m n) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num)
    _ ≤ 4 * D := mul_le_mul_of_nonneg_left (h m hm hmn) (by norm_num)

/-- From the finite-horizon recurrence to summability, the uniform
n^(-1/2) tail estimate and the n^(-3/2) pointwise estimate. -/
theorem decay (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hmono : Antitone a)
    (hβ : 0 < β) (hβ' : β < 1) (hC : 0 ≤ C) (h : ∀ N, Recurrence a N β C) :
    Summable a ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      (∑' i : ℕ, a (n+i)) ≤ D / √n ∧ a n ≤ 4 * D / ((n : ℝ) * √n) := by
  have hb : √β < 1 := by simpa using Real.sqrt_lt_sqrt hβ.le hβ'
  have hc := div_nonneg hC (sub_nonneg.mpr hb.le)
  obtain ⟨m, hlt⟩ := exists_nat_gt ((2 * (C / (1 - √β))) ^ 2)
  have hm' : 0 < (m : ℝ) := lt_of_le_of_lt (sq_nonneg _) hlt
  have hm : 0 < m := by exact_mod_cast hm'
  have hmC : 2 * (C / (1 - √β)) ≤ √m :=
    (Real.le_sqrt (by positivity) hm'.le).mpr hlt.le
  let D := C / (1 - √β) * (2 * m)
  have hd : 0 ≤ D := mul_nonneg hc (by positivity)
  have ht (n N : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : √n * late a n N ≤ D :=
    late_bound ha ha' hβ hβ' hC (h N) hm hmC hn hnN
  refine ⟨summable ha (D := 2 * m) (by positivity)
    (fun N => total_bound ha ha' hβ hβ' (h N) hm hmC), D, hd, ?_⟩
  intro n hn
  refine ⟨infinite_tail ha hd hn (fun N hN => ht n N hn hN), ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact pointwise ha hmono hn (fun k hk hkn => ht k n hk hkn)

end ReturnTail
end RandomWalks
