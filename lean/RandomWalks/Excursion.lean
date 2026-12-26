import RandomWalks.Renewal

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-!
A bridge is split at its first visit strictly after time a.
All identities are coefficient identities for renewal sequences.
Truncation at a includes time a.
-/

def truncate (a : ℕ) (p : Seq) : Seq := fun i => if i ≤ a then p i else 0
def beyond (a : ℕ) (p : Seq) : Seq := p - truncate a p

theorem truncate_le {p : Seq} (hp : ∀ i, 0 ≤ p i) (a i : ℕ) :
    truncate a p i ≤ p i := by
  unfold truncate
  split <;> simp [hp]

theorem truncate_nonneg {p : Seq} (hp : ∀ i, 0 ≤ p i) (a i : ℕ) :
    0 ≤ truncate a p i := by
  unfold truncate
  split <;> simp [hp]

theorem beyond_nonneg {p : Seq} (hp : ∀ i, 0 ≤ p i) (a i : ℕ) :
    0 ≤ beyond a p i :=
  sub_nonneg.mpr (truncate_le hp a i)

theorem beyond_eq {p : Seq} {i a : ℕ} (hi : a < i) : beyond a p i = p i := by
  simp [beyond, truncate, not_le.mpr hi]

theorem beyond_zero {p : Seq} {i a : ℕ} (hi : i ≤ a) : beyond a p i = 0 := by
  simp [beyond, truncate, hi]

theorem conv_nonneg {p f : Seq} (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    0 ≤ conv p f n :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (hf _)

theorem conv_mono {p f g : Seq} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) (n : ℕ) :
    conv p f n ≤ conv p g n :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hp i)

/-- Sum only the nonzero rows of a truncated convolution. -/
theorem conv_truncate {a n : ℕ} (ha : a ≤ n) (p f : Seq) :
    conv (truncate a p) f n = ∑ i ∈ range (a+1), p i * f (n-i) := by
  unfold conv
  refine Eq.trans (sum_subset (range_mono (Nat.succ_le_succ ha)) ?_).symm ?_
  · intro i _ hi
    rw [mem_range] at hi
    simp [truncate, show ¬i ≤ a by omega]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [truncate, show i ≤ a by omega]

/-- Law of the first renewal strictly after a, with the last renewal up to a summed out. -/
def entry (p f : Seq) (a : ℕ) : Seq :=
  conv (truncate a p) f - (truncate a p - unitMass)

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

theorem entry_zero {i a : ℕ} (hi : i ≤ a) : entry p f a i = 0 := by
  have r : conv (truncate a p) f i = conv f p i := by
    rw [conv_comm f p]
    unfold conv
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp [truncate, show j ≤ a by omega]
  have e := congrFun h.equation i
  simp only [Pi.add_apply] at e
  simp only [entry, Pi.sub_apply, r, truncate, if_pos hi]
  linarith

omit h in
theorem entry_eq {i a : ℕ} (hi : a < i) :
    entry p f a i = ∑ j ∈ range (a + 1), p j * f (i-j) := by
  simp only [entry, Pi.sub_apply, conv_truncate hi.le, truncate, if_neg (not_le.mpr hi),
    unitMass, if_neg (by omega : i ≠ 0)]
  ring

theorem entry_nonneg (a i : ℕ) : 0 ≤ entry p f a i := by
  rcases le_or_gt i a with hi | hi
  · rw [h.entry_zero hi]
  · rw [entry_eq hi]
    exact sum_nonneg fun j _ => mul_nonneg (h.p_nonneg _) (h.f_nonneg _)

/-- The strong Markov decomposition after the cut, derived from renewal alone. -/
theorem entry_conv (a : ℕ) : conv (entry p f a) p = beyond a p := by
  have e : conv f p = p - unitMass :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.equation.symm)
  rw [entry, sub_conv, sub_conv, unitMass_conv, conv_assoc, e, conv_sub, conv_unitMass]
  funext n
  simp only [beyond, Pi.sub_apply]
  ring

theorem bridge_split {n a : ℕ} (han : a < n) :
    conv (entry p f a) (truncate a p) n + conv (entry p f a) (beyond a p) n = p n := by
  have r : truncate a p + beyond a p = p := by
    rw [beyond, add_sub_cancel]
  change (conv (entry p f a) (truncate a p) + conv (entry p f a) (beyond a p)) n = _
  rw [← conv_add, r, h.entry_conv, beyond_eq han]

omit h in
theorem bridge_rectangle {n a : ℕ} (ha : 2*a < n) :
    conv (entry p f a) (truncate a p) n =
      ∑ j ∈ range (a+1), p j * ∑ i ∈ range (a+1), p i * f (n-j-i) := by
  rw [conv_comm, conv_truncate (by omega : a ≤ n)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [entry_eq (by omega : a < n-j)]

/-- The mass of bridges with one long excursion between the two end segments.
The bounds need monotonicity of f only on the interval [n-2a,n]. -/
theorem bridge_bounds {n a : ℕ} {l u : ℝ} (ha : 2*a < n)
    (hf : ∀ k, n-2*a ≤ k → k ≤ n → l ≤ f k ∧ f k ≤ u) :
    cumul p a ^ 2 * l ≤ conv (entry p f a) (truncate a p) n ∧
    conv (entry p f a) (truncate a p) n ≤ cumul p a ^ 2 * u := by
  rw [bridge_rectangle ha]
  have b (j : ℕ) (hj : j ∈ range (a+1)) :
      cumul p a * l ≤ ∑ i ∈ range (a+1), p i * f (n-j-i) ∧
      ∑ i ∈ range (a+1), p i * f (n-j-i) ≤ cumul p a * u := by
    rw [mem_range] at hj
    unfold cumul
    rw [sum_mul, sum_mul]
    constructor
    · apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact mul_le_mul_of_nonneg_left (hf _ (by omega) (by omega)).1 (h.p_nonneg i)
    · apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact mul_le_mul_of_nonneg_left (hf _ (by omega) (by omega)).2 (h.p_nonneg i)
  rw [sq, mul_assoc, mul_assoc]
  unfold cumul
  rw [sum_mul, sum_mul (range (a+1)) p ((∑ i ∈ range (a+1), p i) * u)]
  constructor
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (b j hj).1 (h.p_nonneg j)
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (b j hj).2 (h.p_nonneg j)

theorem bridge_upper {n a : ℕ} (ha : 2*a < n)
    (hf : ∀ k, n-2*a ≤ k → k ≤ n → f n ≤ f k) :
    cumul p a ^ 2 * f n ≤ p n := by
  have up (k : ℕ) : f k ≤ p k := by
    have t := single_le_sum (s := range (k + 1)) (f := fun i => f i * p (k-i))
      (fun i _ => mul_nonneg (h.f_nonneg _) (h.p_nonneg _)) (mem_range.mpr (Nat.lt_succ_self k))
    have e := congrFun h.equation k
    have z : 0 ≤ unitMass k := by unfold unitMass; split <;> simp
    simp only [Nat.sub_self, h.initial, mul_one] at t
    simp only [Pi.add_apply, conv] at e
    linarith
  have c := (h.bridge_bounds (l := f n) (u := cumul p n) ha fun k hk kn => by
    refine ⟨hf k hk kn, (up k).trans ?_⟩
    exact single_le_sum (f := p) (fun i _ => h.p_nonneg i) (mem_range.mpr (by omega))).1
  exact c.trans ((le_add_of_nonneg_right
    (conv_nonneg (h.entry_nonneg a) (beyond_nonneg h.p_nonneg a) n)).trans_eq
    (h.bridge_split (by omega : a < n)))

end Renewal
end RandomWalks
