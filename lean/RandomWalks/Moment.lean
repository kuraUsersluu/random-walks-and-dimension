import Mathlib.Analysis.MeanInequalities
import RandomWalks.Chebyshev

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-! The finite spectral-measure form of the moment estimate.
The weights below may have either sign. No eigenvalue restriction is imposed. -/
namespace Carne

variable {ι : Type*} {s : Finset ι} {c x : ι → ℝ} {j n r : ℕ}

lemma avg_sum (s : Finset ι) (j : ℕ) (f : ι → ℕ → ℝ) :
    avg j (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, avg j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s h ih =>
    simp only [sum_insert h, avg_add, ih]

/-- Orthogonality to the monomials implies orthogonality to the discarded terms. -/
lemma vanish_T (h : ∀ m < r, ∑ i ∈ s, c i * x i ^ m = 0)
    (a : ℝ) (k m : ℕ) (hk : k + m < r) :
    ∑ i ∈ s, c i * x i ^ m * T k (x i / a) = 0 := by
  induction k using Nat.twoStepInduction generalizing m with
  | zero => simpa [T] using h m (by omega)
  | one =>
    calc
      _ = (∑ i ∈ s, c i * x i ^ (m+1)) / a := by
          rw [sum_div]
          apply sum_congr rfl
          intro i _
          rw [T, pow_succ]
          ring
      _ = 0 := by rw [h (m+1) (by omega), zero_div]
  | more k h₀ h₁ =>
    calc
      _ = 2 / a * (∑ i ∈ s, c i * x i ^ (m+1) * T (k+1) (x i / a)) -
          (∑ i ∈ s, c i * x i ^ m * T k (x i / a)) := by
          rw [mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [T, pow_succ]
          ring
      _ = 0 := by rw [h₁ (m+1) (by omega), h₀ m (by omega)]; ring

lemma remove_low (h : ∀ m < r, ∑ i ∈ s, c i * x i ^ m = 0)
    {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∑ i ∈ s, c i * x i ^ j = ∑ i ∈ s, c i * (a ^ j * remainder j r (x i / a)) := by
  have he : ∀ k, ∑ i ∈ s, c i * a ^ j * T k (x i / a) =
      ∑ i ∈ s, c i * a ^ j * (if r ≤ k then T k (x i / a) else 0) := by
    intro k
    by_cases hk : r ≤ k
    · simp [hk]
    have h₀ := vanish_T h a k 0 (by omega)
    simp only [pow_zero, mul_one] at h₀
    simp only [if_neg hk, mul_zero, sum_const_zero]
    convert congrArg (fun t => a ^ j * t) h₀ using 1
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    · simp
  calc
    _ = ∑ i ∈ s, c i * a ^ j * avg j (fun k => T k (x i / a)) := by
        apply sum_congr rfl
        intro i _
        rw [expansion, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos ha j).ne']
    _ = avg j (fun k => ∑ i ∈ s, c i * a ^ j * T k (x i / a)) := by
        rw [avg_sum s j (fun i k => c i * a ^ j * T k (x i / a))]
        simp only [avg_mul]
    _ = avg j (fun k => ∑ i ∈ s,
            c i * a ^ j * (if r ≤ k then T k (x i / a) else 0)) := by
        exact congrArg (avg j) (funext he)
    _ = _ := by
        rw [avg_sum s j (fun i k => c i * a ^ j * (if r ≤ k then T k (x i / a) else 0))]
        simp only [avg_mul, remainder, mul_assoc]

lemma cutoff (h : ∀ m < r, ∑ i ∈ s, c i * x i ^ m = 0)
    (hc : ∑ i ∈ s, |c i| ≤ 1) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    |∑ i ∈ s, c i * x i ^ j| ≤
      a ^ j * tail j r + ∑ i ∈ s, |c i| * max (|x i|^j - a^j) 0 := by
  rw [remove_low h ha]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, |c i| * (a^j * tail j r + max (|x i|^j - a^j) 0) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (scaled_bound j r _ ha) (abs_nonneg _)
    _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
        have ht := tail_nonneg j r
        exact add_le_add (mul_le_of_le_one_left (mul_nonneg (pow_pos ha j).le ht) hc) le_rfl

lemma tangent {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hjn : j < n) :
    (n:ℝ) * u^(n-j) * y^j ≤ ((n:ℝ) - j) * u^n + (j:ℝ) * y^n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : (j:ℝ) ≤ n := by exact_mod_cast hjn.le
  have h := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg (sub_nonneg.mpr hle) hn.le) (div_nonneg (Nat.cast_nonneg j) hn.le)
    (pow_nonneg hu n) (pow_nonneg hy n) (by field_simp; ring)
  rw [← Real.rpow_natCast_mul hu, ← Real.rpow_natCast_mul hy,
    mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne',
    ← Nat.cast_sub hjn.le, Real.rpow_natCast, Real.rpow_natCast] at h
  push_cast [Nat.cast_sub hjn.le] at h
  field_simp at h
  linarith

/-- Applying the cutoff at the tangent of y ↦ y^(n/j). -/
lemma scaled_moment (h : ∀ m < r, ∑ i ∈ s, c i * x i ^ m = 0)
    (hc : ∑ i ∈ s, |c i| ≤ 1) (hj : 0 < j) (hjn : j < n)
    {u : ℝ} (hu : 0 < u) :
    (n:ℝ) * u^(n-j) * |∑ i ∈ s, c i * x i ^ j| ≤
      ((n:ℝ) - j) * u^n * tail j r + (j:ℝ) * ∑ i ∈ s, |c i| * |x i|^n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (j:ℝ) < n := by exact_mod_cast hjn
  let a := ((((n:ℝ) - j) / n) * u^j) ^ (j:ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos
    (mul_pos (div_pos (sub_pos.mpr hlt) hn) (pow_pos hu _)) _
  have ha' : (n:ℝ) * u^(n-j) * a^j = ((n:ℝ) - j) * u^n := by
    unfold a
    rw [Real.rpow_inv_natCast_pow (mul_pos (div_pos (sub_pos.mpr hlt) hn) (pow_pos hu j)).le hj.ne']
    have hh := pow_add u (n-j) j
    rw [Nat.sub_add_cancel hjn.le] at hh
    rw [hh]
    field_simp
  refine (mul_le_mul_of_nonneg_left (cutoff h hc ha j) (by positivity :
    (0 : ℝ) ≤ n * u^(n-j))).trans ?_
  rw [mul_add, ← mul_assoc, ha', mul_sum, mul_sum]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro i _
  rw [mul_left_comm _ (|c i|), mul_left_comm (j:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, ha']
  exact max_le (by linarith [tangent (abs_nonneg (x i)) hu.le hjn]) (by positivity)

/-- Scalar optimization in integer powers, including a zero tail mass. -/
lemma optimize {A B H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 ≤ H)
    (hj : 0 < j) (hjn : j < n)
    (h : ∀ u : ℝ, 0 < u → (n:ℝ) * u^(n-j) * A ≤
      ((n:ℝ) - j) * u^n * H + (j:ℝ) * B) :
    A^n ≤ H^(n-j) * B^j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hlt : (j:ℝ) < n := by exact_mod_cast hjn
  rcases ha.eq_or_lt with he | hA
  · rw [← he, zero_pow (by omega : n ≠ 0)]
    positivity
  have hH : 0 < H := by
    by_contra! he
    have hz := le_antisymm he ht
    let u := 1 + B/A
    have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
    have hv : B < u^(n-j) * A := by
      have hx := pow_le_pow_right₀ hu (by omega : 1 ≤ n-j)
      rw [pow_one] at hx
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hx ha)
      unfold u
      rw [add_mul, one_mul, div_mul_cancel₀ _ hA.ne']
      linarith
    have hc := h u (by linarith)
    rw [hz, mul_zero, zero_add, mul_assoc] at hc
    exact (not_lt_of_ge hc) (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hlt.le hb) (mul_lt_mul_of_pos_left hv hn))
  let u := (A/H) ^ (j:ℝ)⁻¹
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos hA hH) _
  have he : A = H * u^j := by
    unfold u
    rw [Real.rpow_inv_natCast_pow (by positivity) hj.ne', mul_div_cancel₀ _ hH.ne']
  have hh : u^(n-j) * u^j = u^n := by
    rw [← pow_add, Nat.sub_add_cancel hjn.le]
  have hc := h u hu
  rw [he, mul_assoc, mul_left_comm (u^(n-j)) H, hh] at hc
  have he' : H * u^n ≤ B := by
    apply le_of_mul_le_mul_left _ hj'
    linarith
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) he' j) (pow_nonneg ht (n-j)))
  rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjn.le,
    ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The spectral moment bound for a finite signed measure of total variation ≤ 1. -/
theorem moment_bound (h : ∀ m < r, ∑ i ∈ s, c i * x i ^ m = 0)
    (hc : ∑ i ∈ s, |c i| ≤ 1) (hj : 0 < j) (hjn : j < n) :
    |∑ i ∈ s, c i * x i ^ j| ^ n ≤
      tail j r ^ (n-j) * (∑ i ∈ s, |c i| * |x i|^n)^j := by
  apply optimize (abs_nonneg _) (by positivity) (tail_nonneg j r) hj hjn
  exact fun _ hu => scaled_moment h hc hj hjn hu

end Carne
end RandomWalks
