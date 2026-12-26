import RandomWalks.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt

/-! Tilted moments on a single clock. We index the logarithmic slope by
its left endpoint, as in the estimate for the middle of a bridge. -/

def d (a : Seq) (n : ℕ) : ℝ := log (a n / a (n+1))
def b (a : Seq) (j i : ℕ) : ℝ := a i * exp (i * d a j)
def c (a : Seq) (j : ℕ) : ℝ := b a j j

/-- A positive decreasing sequence of log-convex moments. -/
structure Moments (a : Seq) : Prop where
  pos : ∀ n, 0 < a n
  mono : Antitone a
  slope : Antitone (d a)

variable {a : Seq} (h : Moments a) {i j k n : ℕ}
include h

lemma d_nonneg (i : ℕ) : 0 ≤ d a i :=
  log_nonneg ((one_le_div (h.pos _)).mpr (h.mono (Nat.le_succ i)))

lemma b_pos (j i : ℕ) : 0 < b a j i := mul_pos (h.pos i) (exp_pos _)
lemma c_pos (i : ℕ) : 0 < c a i := b_pos h i i

lemma log_d (i : ℕ) : d a i = log (a i) - log (a (i+1)) :=
  log_div (h.pos _).ne' (h.pos _).ne'

lemma log_b (j i : ℕ) : log (b a j i) = log (a i) + i * d a j := by
  rw [b, log_mul (h.pos _).ne' (exp_pos _).ne', log_exp]

lemma log_c (i : ℕ) : log (c a i) = log (a i) + i * d a i := log_b h i i

/-- Secant estimates at both endpoints. -/
theorem secant (hij : i ≤ j) :
    (j - (i:ℝ)) * d a j ≤ log (a i) - log (a j) ∧
    log (a i) - log (a j) ≤ (j - (i:ℝ)) * d a i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have u := mul_le_mul_of_nonneg_left (h.slope (Nat.le_succ j))
      (sub_nonneg.mpr (Nat.cast_le.mpr hj : (i:ℝ) ≤ j))
    rw [Nat.cast_succ]
    constructor
    · linarith only [u, ih.1, log_d h j, h.slope (Nat.le_succ j)]
    · linarith only [ih.2, log_d h j, h.slope hj]

/-- The tilt at j has its minimum at j. -/
theorem b_min (j i : ℕ) : c a j ≤ b a j i := by
  rw [← log_le_log_iff (c_pos h _) (b_pos h _ _), log_c h, log_b h]
  rcases le_total i j with hi | hi
  · linarith only [(secant h hi).1]
  · linarith only [(secant h hi).2]

lemma b_early (hij : i ≤ j) : b a j i ≤ c a i := by
  rw [← log_le_log_iff (b_pos h _ _) (c_pos h _), log_b h, log_c h]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.slope hij) (Nat.cast_nonneg i)) _

theorem c_antitone : Antitone (c a) :=
  fun i j hij => (b_min h j i).trans (b_early h hij)

theorem b_lower (hjn : j ≤ n) (i : ℕ) : c a n ≤ b a j i :=
  (c_antitone h hjn).trans (b_min h j i)

theorem b_early_mono (hik : i ≤ k) (hkj : k ≤ j) : b a j k ≤ b a j i := by
  rw [← log_le_log_iff (b_pos h _ _) (b_pos h _ _), log_b h, log_b h]
  have u := mul_le_mul_of_nonneg_left (h.slope hkj)
    (sub_nonneg.mpr (Nat.cast_le.mpr hik : (i:ℝ) ≤ k))
  linarith only [u,(secant h hik).1]

theorem b_late (hji : j ≤ i) (hin : i ≤ n) :
    b a j i ≤ c a j * exp ((i-(j:ℝ))*(d a j-d a n)) := by
  rw [← log_le_log_iff (b_pos h _ _) (mul_pos (c_pos h _) (exp_pos _)),
    log_mul (c_pos h _).ne' (exp_pos _).ne', log_b h, log_c h, log_exp]
  have u := mul_le_mul_of_nonneg_left (h.slope hin)
    (sub_nonneg.mpr (Nat.cast_le.mpr hji : (j:ℝ) ≤ i))
  linarith only [u,(secant h hji).1]

/-- A return conditioned on another return at twice the time lies
between two tilted moments. -/
theorem midpoint (i : ℕ) :
    c a (2*i) ≤ a i ^ 2 / a (2*i) ∧ a i ^ 2 / a (2*i) ≤ c a i := by
  have m := div_pos (sq_pos_of_pos (h.pos i)) (h.pos (2*i))
  have t := secant h (show i ≤ 2*i by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at t
  rw [← log_le_log_iff (c_pos h _) m, ← log_le_log_iff m (c_pos h _), log_c h, log_c h,
    log_div (sq_pos_of_pos (h.pos i)).ne' (h.pos _).ne', log_pow, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith only [t.1,t.2]

/-- Moving an interior visit towards the midpoint increases its
conditional probability, with the distance from the starting point fixed. -/
theorem bridge_majorant (hi : 2*i ≤ n) :
    a i * a (n-i) / a n ≤ a i ^ 2 / a (2*i) := by
  have t (k : ℕ) (hk : i ≤ k) :
      log (a k) - log (a (k+i)) ≤ log (a i) - log (a (2*i)) := by
    induction k, hk using Nat.le_induction with
    | base => rw [two_mul]
    | succ k _ ih =>
      rw [Nat.succ_add]
      linarith only [ih, h.slope (Nat.le_add_right k i), log_d h k, log_d h (k+i)]
  have u := t (n-i) (by omega)
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at u
  rw [← log_le_log_iff (div_pos (mul_pos (h.pos _) (h.pos _)) (h.pos _))
    (div_pos (sq_pos_of_pos (h.pos _)) (h.pos _)),
    log_div (mul_pos (h.pos _) (h.pos _)).ne' (h.pos _).ne',
    log_div (sq_pos_of_pos (h.pos _)).ne' (h.pos _).ne',
    log_mul (h.pos _).ne' (h.pos _).ne', log_pow, Nat.cast_ofNat]
  linarith only [u]

/-- The logarithmic error in shortening a bridge by k steps. -/
theorem shift (h₀ : a 0 = 1) (hk : k ≤ n) :
    0 ≤ log (a (n-k) / a n) ∧
    (n:ℝ) * log (a (n-k) / a n) ≤ k * (-log (a n)) := by
  refine ⟨log_nonneg ((one_le_div (h.pos _)).mpr (h.mono (Nat.sub_le n k))), ?_⟩
  have u := (secant h (Nat.zero_le (n-k))).1
  have v := (secant h (Nat.sub_le n k)).2
  rw [Nat.cast_zero, h₀, log_one, Nat.cast_sub hk] at u
  rw [Nat.cast_sub hk] at v
  rw [log_div (h.pos _).ne' (h.pos _).ne']
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (Nat.cast_le.mpr hk : (k:ℝ) ≤ n))]

theorem slope_gap (hkn : k ≤ n) :
    k * (d a k - d a n) ≤ log (c a k / c a n) := by
  rw [log_div (c_pos h _).ne' (c_pos h _).ne', log_c h, log_c h]
  linarith only [(secant h hkn).1]

omit h

/-- Positive-time records allow an arbitrary comparison profile g.
The power estimate uses g n = n^(-ν), and a volume correction or
a logarithmic factor can be included in the same profile. -/
def Record (a g : Seq) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → c a k / g k ≤ c a n / g n

variable {g : Seq}

theorem dominating_record (hn : 1 ≤ n) :
    ∃ k, k ≤ n ∧ Record a g k ∧ c a n / g n ≤ c a k / g k := by
  obtain ⟨k, hk, hm⟩ := exists_max_image (Icc 1 n) (fun i => c a i / g i)
    ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
  exact ⟨k,hk₁,⟨hk₀,fun i hi hik => hm i (mem_Icc.mpr ⟨hi,hik.trans hk₁⟩)⟩,
    hm n (mem_Icc.mpr ⟨hn,le_rfl⟩)⟩

theorem bounded_iff_records {C : ℝ} :
    (∀ n, 1 ≤ n → c a n / g n ≤ C) ↔ (∀ n, Record a g n → c a n / g n ≤ C) := by
  refine ⟨fun hu n hr => hu n hr.1, fun hu n hn => ?_⟩
  obtain ⟨k,_,hr,hle⟩ := dominating_record (a := a) (g := g) hn
  exact hle.trans (hu k hr)

variable (hg : ∀ k, 1 ≤ k → 0 < g k) (hr : Record a g n)
include hg hr

theorem record_sum :
    cumul (c a) n ≤ a 0 + c a n / g n * ∑ i ∈ range n, g (i+1) := by
  unfold cumul
  rw [sum_range_succ', add_comm, mul_sum]
  have e : c a 0 = a 0 := by simp [c, b]
  rw [e]
  exact add_le_add le_rfl (sum_le_sum fun i hi => (div_le_iff₀ (hg _ (by omega))).mp
    (hr.2 _ (by omega) (mem_range.mp hi)))

include h

theorem record_sum_of_summable (hs : Summable (fun i => g (i+1))) :
    cumul (c a) n ≤ a 0 + c a n / g n * ∑' i, g (i+1) := by
  apply (record_sum hg hr).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun i _ => (hg (i+1) (by omega)).le))
    (div_pos (c_pos h _) (hg n hr.1)).le)

theorem record_gap (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * (d a k - d a n) ≤ log (c a k / c a n) ∧
    log (c a k / c a n) ≤ log (g k / g n) := by
  refine ⟨slope_gap h hkn, log_le_log (div_pos (c_pos h _) (c_pos h _)) ?_⟩
  rw [div_le_div_iff₀ (c_pos h _) (hg n hr.1)]
  rw [mul_comm (g k)]
  exact (div_le_div_iff₀ (hg k hk) (hg n hr.1)).mp (hr.2 k hk hkn)

/-- If the comparison profile changes with the slope, absorb the
corresponding error into the left side of the record inequality. -/
theorem record_absorb (hk : 1 ≤ k) (hkn : k ≤ n) {A B : ℝ}
    (ht : log (g k / g n) ≤ A + B * (d a k - d a n + 1/k))
    (hb : 2*B ≤ k) :
    log (c a k / c a n) ≤ 2*A+1 := by
  obtain ⟨u,v⟩ := record_gap h hg hr hk hkn
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w := mul_le_mul_of_nonneg_right hb
    (add_nonneg (sub_nonneg.mpr (h.slope hkn)) (one_div_pos.mpr kp).le)
  have e : (k:ℝ)*(1/k) = 1 := by field_simp
  linarith only [u,v,ht,w,e]

/-- Uniform control on the interval from j to n from a single comparison
of the profile at its endpoints. -/
theorem record_window (hj : 1 ≤ j) (hjn : j ≤ n) {M L : ℝ}
    (hm : (n:ℝ) ≤ M*j) (hl : log (g j / g n) ≤ L) :
    n * (d a j - d a n) ≤ M*L := by
  have jp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have mp : 0 ≤ M := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg n).trans hm) jp
  have t := record_gap h hg hr hj hjn
  linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (h.slope hjn)),
    mul_le_mul_of_nonneg_left (t.1.trans (t.2.trans hl)) mp]

end Tilt
end RandomWalks
