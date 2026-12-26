import RandomWalks.Convolution

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-! The scalar estimate in the spectral moment argument.
The absolute value of the simple walk on the line is a nearest-neighbor
chain on ℕ, reflected at zero. Its law, including the parity restriction,
is generated here by the transition operator. -/
namespace Carne

def step (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 1
  | i+1 => (f i + f (i+2)) / 2

def avg : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | j+1, f => avg j (step f)

/-- Probability that the absolute displacement is at least r after j steps. -/
def tail (j r : ℕ) : ℝ := avg j (fun i => if r ≤ i then 1 else 0)

lemma avg_const (j : ℕ) (c : ℝ) : avg j (fun _ => c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [avg, show step (fun _ => c) = fun _ => c by
      funext i
      cases i <;> simp [step]]
    exact ih

lemma avg_lin (j : ℕ) (f g : ℕ → ℝ) (c : ℝ) :
    avg j (fun i => c * f i + g i) = c * avg j f + avg j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    rw [avg, avg, avg, ← ih, show step (fun i => c * f i + g i) =
      (fun i => c * step f i + step g i) by
        funext i
        cases i <;> simp [step]
        ring]

lemma avg_mul (j : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avg j (fun i => c * f i) = c * avg j f := by
  simpa [avg_const] using avg_lin j f (fun _ => 0) c

lemma avg_add (j : ℕ) (f g : ℕ → ℝ) :
    avg j (fun i => f i + g i) = avg j f + avg j g := by
  simpa using avg_lin j f g 1

lemma avg_mono (j : ℕ) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) : avg j f ≤ avg j g := by
  induction j generalizing f g with
  | zero => exact h 0
  | succ j ih =>
    rw [avg, avg]
    apply ih
    rintro (_ | i)
    · exact h 1
    · exact div_le_div_of_nonneg_right (add_le_add (h i) (h (i+2))) (by norm_num)

lemma avg_abs (j : ℕ) {f g : ℕ → ℝ} (h : ∀ i, |f i| ≤ g i) :
    |avg j f| ≤ avg j g := by
  apply abs_le.mpr
  constructor
  · have a := avg_mono j (f := fun i => (-1 : ℝ) * f i) (g := g)
      (fun i => by simpa using (neg_le_abs (f i)).trans (h i))
    rw [avg_mul, neg_one_mul] at a
    linarith
  · exact avg_mono j fun i => (le_abs_self _).trans (h i)

lemma tail_nonneg (j r : ℕ) : 0 ≤ tail j r := by
  unfold tail
  apply le_trans (avg_const j 0).symm.le
  apply avg_mono
  intro i
  split <;> norm_num

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | i+2, x => 2 * x * T (i+1) x - T i x

theorem expansion (j : ℕ) (x : ℝ) :
    avg j (fun i => T i x) = x ^ j := by
  induction j with
  | zero => simp [avg, T]
  | succ j ih =>
    have hx : step (fun i => T i x) = fun i => x * T i x := by
      funext i
      cases i <;> simp [step, T]
      ring
    rw [avg, hx, avg_mul, ih, pow_succ']

lemma T_neg (i : ℕ) (x : ℝ) : T i (-x) = (-1 : ℝ)^i * T i x := by
  induction i using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more i hi hi1 =>
    rw [T, T, hi, hi1, pow_succ, pow_succ]
    ring

lemma T_outside {x : ℝ} (hx : 1 ≤ x) (i : ℕ) :
    1 ≤ T i x ∧ T i x ≤ T (i+1) x := by
  induction i with
  | zero => simpa [T]
  | succ i ih =>
    have h := ih.1.trans ih.2
    refine ⟨h, ?_⟩
    rw [T]
    nlinarith [ih.2, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ T (i+1) x by linarith)]

lemma T_energy (i : ℕ) (x : ℝ) :
    T (i+1) x ^ 2 + T i x ^ 2 - 2*x*T (i+1) x*T i x = 1 - x^2 := by
  induction i with
  | zero => simp [T]; ring
  | succ i ih =>
    rw [T]
    linear_combination ih

lemma T_inside {x : ℝ} (hx : |x| ≤ 1) (i : ℕ) : |T i x| ≤ 1 := by
  rcases lt_or_eq_of_le hx with h | h
  · have hd : 0 < 1 - x^2 := by
      have hb := abs_lt.mp h
      nlinarith [mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hb.1)]
    have he : (1 - x^2) * (1 - T i x ^ 2) = (T (i+1) x - x*T i x)^2 := by
      linear_combination -(T_energy i x)
    have h₁ : 0 ≤ 1 - T i x ^ 2 :=
      nonneg_of_mul_nonneg_right (he.symm ▸ sq_nonneg _) hd
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (T i x - 1), sq_nonneg (T i x + 1)]
  · have hu (m : ℕ) : T m 1 = 1 := by
      induction m using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more m h₀ h₁ => rw [T, h₀, h₁]; norm_num
    by_cases hx' : 0 ≤ x
    · rw [abs_of_nonneg hx'] at h
      simp [h, hu]
    · rw [abs_of_neg (not_le.mp hx')] at h
      rw [show x = -1 by linarith, T_neg, hu, abs_mul, abs_pow]
      simp

lemma avg_sign (j : ℕ) (f : ℕ → ℝ) :
    avg j (fun i => (-1 : ℝ)^i * f i) = (-1 : ℝ)^j * avg j f := by
  induction j generalizing f with
  | zero => simp [avg]
  | succ j ih =>
    have hs : step (fun i => (-1 : ℝ)^i * f i) =
        fun i => (-1 : ℝ)^i * (-1 * step f i) := by
      funext i
      cases i <;> simp [step, pow_succ]
      ring
    rw [avg, avg, hs, ih, avg_mul, pow_succ, mul_assoc]

/-- The terms left after discarding all polynomials of degree less than r. -/
def remainder (j r : ℕ) (x : ℝ) :=
  avg j (fun i => if r ≤ i then T i x else 0)

lemma remainder_neg (j r : ℕ) (x : ℝ) :
    remainder j r (-x) = (-1 : ℝ)^j * remainder j r x := by
  unfold remainder
  rw [← avg_sign]
  congr 1
  funext i
  split <;> simp [T_neg]

lemma remainder_large (j r : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |remainder j r x| ≤ tail j r + (x^j - 1) := by
  have ha : |remainder j r x| ≤
      avg j (fun i => ((if r ≤ i then (1:ℝ) else 0) + T i x) + (-1)) := by
    apply avg_abs
    intro i
    have hi := (T_outside hx i).1
    split <;> simp [abs_of_nonneg (show 0 ≤ T i x by linarith)]
    linarith
  rw [avg_add, avg_add, avg_const, expansion] at ha
  unfold tail
  linarith

/-- Pointwise cutoff estimate, before integration against the spectral measure. -/
theorem remainder_bound (j r : ℕ) (x : ℝ) :
    |remainder j r x| ≤ tail j r + max (|x|^j - 1) 0 := by
  rcases le_total |x| 1 with h | h
  · have ht : |remainder j r x| ≤ tail j r := by
      apply avg_abs
      intro i
      split
      · exact T_inside h i
      · simp
    exact ht.trans (le_add_of_nonneg_right (le_max_right _ _))
  · have he : |remainder j r (|x|)| = |remainder j r x| := by
      by_cases h₀ : 0 ≤ x
      · rw [abs_of_nonneg h₀]
      · rw [abs_of_neg (not_le.mp h₀), remainder_neg, abs_mul, abs_pow]
        simp
    rw [← he]
    exact (remainder_large j r h).trans (add_le_add_right (le_max_left _ _) _)

lemma scaled_bound (j r : ℕ) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    |a^j * remainder j r (x/a)| ≤ a^j * tail j r + max (|x|^j - a^j) 0 := by
  rw [abs_mul, abs_of_pos (pow_pos ha j)]
  refine (mul_le_mul_of_nonneg_left (remainder_bound j r (x/a)) (pow_pos ha j).le).trans ?_
  rw [mul_add, mul_max_of_nonneg _ _ (pow_pos ha j).le, mul_zero, mul_sub, mul_one,
    abs_div, abs_of_pos ha, div_pow, mul_div_cancel₀ _ (pow_pos ha j).ne']

end Carne
end RandomWalks
