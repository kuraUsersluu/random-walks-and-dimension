import RandomWalks.Excursion

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-!
Endpoint and interior visits to a renewal bridge. The normalizing
coefficient p n is kept on both sides throughout. In particular no
conditioning on a null event is involved.
-/

theorem conv_edge {p : Seq} (hp : ∀ i, 0 ≤ p i) (hm : Antitone p)
    {a n : ℕ} (han : a ≤ n) :
    cumul p a * p n ≤ conv (truncate a p) p n := by
  rw [conv_truncate han, cumul, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le n i)) (hp i)

theorem conv_split {p : Seq} {a n : ℕ} (han : 2*a < n) :
    conv p p n =
      2 * conv (truncate a p) p n + conv (beyond a p) (beyond a p) n := by
  have e : conv (truncate a p) (truncate a p) n = 0 := by
    rw [conv_truncate (by omega : a ≤ n)]
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [truncate, if_neg (by omega : ¬ n - i ≤ a), mul_zero]
  rw [beyond, sub_conv, conv_sub, conv_sub, conv_comm p (truncate a p)]
  simp only [Pi.sub_apply, e]
  ring

/-- A visit just beyond the inner cut produces at least G_a visits
up to the outer cut in unnormalized bridge mass. -/
theorem visits_after {p : Seq} (hp : ∀ i, 0 ≤ p i) (hm : Antitone p)
    (a n : ℕ) :
    beyond (2*a) p n * cumul p a ≤ conv (truncate a p) (beyond a p) n := by
  by_cases hn : n ≤ 2*a
  · rw [beyond_zero hn, zero_mul]
    exact conv_nonneg (truncate_nonneg hp a) (beyond_nonneg hp a) n
  rw [beyond_eq (not_le.mp hn), mul_comm, conv_truncate (by omega : a ≤ n), cumul, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [beyond_eq (by omega : a < n-i)]
  exact mul_le_mul_of_nonneg_left (hm (Nat.sub_le n i)) (hp i)

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

/-- Interior visits dominate the mass of bridges meeting [2a+1,n-2a-1]
times the Green sum through a. -/
theorem middle_bound (hm : Antitone p) (a n : ℕ) :
    conv (entry p f (2*a)) (beyond (2*a) p) n * cumul p a ≤
      conv (beyond a p) (beyond a p) n := by
  have b : ∀ i, conv (entry p f (2*a)) (truncate a p) i ≤ beyond a p i := by
    intro i
    apply le_trans (conv_mono (h.entry_nonneg (2*a)) (truncate_le h.p_nonneg a) i)
    rw [h.entry_conv]
    by_cases hi : i ≤ 2*a
    · rw [beyond_zero hi]
      exact beyond_nonneg h.p_nonneg a i
    rw [beyond_eq (by omega : 2*a < i), beyond_eq (by omega : a < i)]
  calc
    _ ≤ conv (entry p f (2*a)) (conv (truncate a p) (beyond a p)) n := by
      rw [conv, sum_mul, conv]
      apply sum_le_sum
      intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (visits_after h.p_nonneg hm a (n-i))
        (h.entry_nonneg (2*a) i)
    _ ≤ _ := by
      rw [← conv_assoc, conv_comm]
      exact conv_mono (beyond_nonneg h.p_nonneg a) b n

/-- Finite local comparison. Under slow variation the two Green factors
are asymptotically equal on the windows used in the limit theorem. -/
theorem bridge_lower (hm : Antitone p) {n a : ℕ} (ha : 4*a < n)
    (hf : ∀ k, n-4*a ≤ k → k ≤ n → f k ≤ f (n-4*a)) :
    3 * (cumul p a * p n) ≤ conv p p n + cumul p a * (cumul p (2*a) ^ 2 * f (n-4*a)) := by
  have right := (h.bridge_bounds (n := n) (a := 2*a) (l := 0) (u := f (n-4*a))
    (by omega) fun k hk hkn => ⟨h.f_nonneg k, hf k (by omega) hkn⟩).2
  have r := mul_le_mul_of_nonneg_left right (cumul_nonneg h.p_nonneg a)
  have splitting := congrArg (fun x => x * cumul p a)
    (h.bridge_split (by omega : 2*a < n))
  dsimp only at splitting
  rw [conv_split (by omega : 2*a < n)]
  linarith only [r, splitting, h.middle_bound hm a n,
    conv_edge h.p_nonneg hm (by omega : a ≤ n)]

/-- Renewal bounds the mass of final gaps longer than a. -/
theorem tail_bound (hm : Antitone p) {n a : ℕ} (ha : a < n) :
    conv (beyond a f) p n ≤ survival f a * p n := by
  have l : cumul f a * p n ≤ conv (truncate a f) p n := by
    rw [conv_truncate ha.le, cumul, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm (Nat.sub_le n i)) (h.f_nonneg i)
  rw [beyond, sub_conv, Pi.sub_apply, h.coeff n (by omega), survival]
  linarith

/-- A local lower bound for first returns forces a small convolution.
The cut is chosen so that the two short intervals are disjoint. -/
theorem conv_upper (hm : Antitone p) {n a : ℕ} (ha : 2*a < n)
    {c : ℝ} (hf : ∀ k, a < k → k ≤ n → c * p k ≤ f k) :
    c * conv p p n ≤ 2 * (survival f a * p n) := by
  have b : c * conv (beyond a p) p n ≤ conv (beyond a f) p n := by
    rw [conv, conv, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h.p_nonneg _)
    rcases le_or_gt k a with hka | hka
    · rw [beyond_zero hka, beyond_zero hka, mul_zero]
    · rw [beyond_eq hka, beyond_eq hka]
      exact hf k hka (by omega)
  have d : c * conv (truncate a p) p n ≤ conv (beyond a f) p n := by
    rw [conv_comm (truncate a p), conv, conv, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    by_cases hka : n-k ≤ a
    · have hk' : a < k := by omega
      simp only [truncate, if_pos hka, beyond_eq hk']
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf k hk' (by omega)) (h.p_nonneg _)
    · rw [truncate, if_neg hka, mul_zero, mul_zero]
      exact mul_nonneg (beyond_nonneg h.f_nonneg a k) (h.p_nonneg _)
  rw [beyond, sub_conv, Pi.sub_apply] at b
  linarith only [b, d, h.tail_bound hm (by omega : a < n)]

end Renewal
end RandomWalks
