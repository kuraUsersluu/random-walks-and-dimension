import RandomWalks.TransitiveKernel

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E}

def square (P : E →L[ℝ] E) : E →L[ℝ] E := (‖P‖^2)⁻¹ • (P^2)

lemma square_entry (x y : V) :
    entry e (square P) x y = (‖P‖^2)⁻¹ * entry e (P^2) x y := by
  rw [entry, square, ContinuousLinearMap.smul_apply, real_inner_smul_right, entry]

lemma square_power (n : ℕ) (x y : V) :
    entry e ((square P)^n) x y = entry e (P^(2*n)) x y / ‖P‖^(2*n) := by
  rw [entry, square, smul_pow, ContinuousLinearMap.smul_apply, real_inner_smul_right,
    inv_pow, ← pow_mul, ← pow_mul, entry, div_eq_mul_inv, mul_comm]

lemma square_symm (hP : P.IsSymmetric) : (square P).IsSymmetric := by
  intro x y
  change ⟪square P x,y⟫ = ⟪x,square P y⟫
  simp only [square, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right, (symm_pow hP 2).apply_clm]

lemma square_positive (hP : P.IsSymmetric) (x : E) : 0 ≤ ⟪x,square P x⟫ := by
  rw [square, ContinuousLinearMap.smul_apply, real_inner_smul_right, pow_two P,
    ContinuousLinearMap.mul_apply, ← hP.apply_clm]
  exact mul_nonneg (by positivity) real_inner_self_nonneg

lemma norm_pos (hr : ∀ x, HasSum (entry e P x) 1) (o : V) : 0 < ‖P‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := (hr o).tsum_eq
  simp [entry, hz] at h

lemma square_norm (hP : P.IsSymmetric) (h0 : 0 < ‖P‖) : ‖square P‖ = 1 := by
  have hl : ‖P‖ ≤ √‖P^2‖ := by
    apply P.opNorm_le_bound (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      hP.apply_clm, ← ContinuousLinearMap.mul_apply, ← pow_two]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((P^2).le_opNorm v) (norm_nonneg _)).trans_eq (by ring))
  have ht : ‖P^2‖ = ‖P‖^2 := by
    apply le_antisymm
    · rw [pow_two, pow_two]
      exact norm_mul_le _ _
    · exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mp hl
  rw [square, norm_smul, Real.norm_of_nonneg (by positivity), ht,
    inv_mul_cancel₀ (by positivity)]

theorem even_bound (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ entry e P x y)
    (hr : ∀ x, HasSum (entry e P x) 1) (o : V) (htr : Transitive e P o)
    (hrho : ‖P‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      entry e (P^(2*n)) o o ≤ C / ((n : ℝ) * √n) * ‖P‖^(2*n) := by
  have h0 := norm_pos hr o
  have hpos (x y : V) : 0 ≤ entry e (square P) x y := by
    rw [square_entry]
    exact mul_nonneg (by positivity) (nonneg_pow he hbasis hn _ _ _)
  have hs : Transitive e (square P) o := by
    intro x
    obtain ⟨g,hg,ht⟩ := htr x
    refine ⟨g,hg,fun y z => ?_⟩
    rw [square_entry, square_entry, preserve_pow he hbasis g ht]
  have hrow (x : V) : HasSum (entry e (square P) x) ((‖P‖^2)⁻¹) := by
    have ht := (stochastic_square hbasis hn hr x).mul_left (‖P‖^2)⁻¹
    rw [mul_one] at ht
    exact (show entry e (square P) x = fun y => (‖P‖^2)⁻¹ * entry e (P^2) x y from
      funext fun _ => square_entry _ _).symm ▸ ht
  have hb : 1 < (‖P‖^2)⁻¹ := by
    rw [one_lt_inv₀ (by positivity)]
    nlinarith
  obtain ⟨_,D,hD,hd⟩ := transitive_decay he hbasis (square_symm hP) (square_positive hP)
    (square_norm hP h0) hpos o hs hrow hb
  refine ⟨4*D, by positivity, fun n hn' => ?_⟩
  have h := (hd n hn').2
  rwa [square_power, div_le_iff₀ (pow_pos h0 _)] at h

/-- Every odd return is bounded by the preceding even one times
the operator norm. -/
lemma odd_bound (hP : P.IsSymmetric) (o : V) (n : ℕ) :
    entry e (P^(2*n+1)) o o ≤ ‖P‖ * entry e (P^(2*n)) o o := by
  rw [entry, entry, two_mul n, pow_succ, pow_add P n n,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ← (symm_pow hP n).apply_clm (e o),
      ← (symm_pow hP n).apply_clm (e o), ← ContinuousLinearMap.mul_apply (P^n) P,
      ← pow_succ, pow_succ', ContinuousLinearMap.mul_apply,
      real_inner_self_eq_norm_sq]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))

lemma rescale {C : ℝ} {n k : ℕ} (hC : 0 ≤ C) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : n ≤ 3*k) :
    C / ((k : ℝ) * √k) ≤ 6*C / ((n : ℝ) * √n) := by
  have hlen : (n : ℝ) ≤ 3 * k := by exact_mod_cast h
  have hs : √(n : ℝ) ≤ 2 * √k := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hlen, Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hlen hs (by positivity) (by positivity)) hC).trans_eq
    (by ring)

/-- Return probability bound for symmetric transitive Markov kernels
of operator norm less than one. No range assumption is used. -/
theorem return_bound (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ entry e P x y)
    (hr : ∀ x, HasSum (entry e P x) 1) (o : V) (htr : Transitive e P o)
    (hrho : ‖P‖ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      entry e (P^n) o o ≤ D * ‖P‖^n / ((n : ℝ) * √n) := by
  obtain ⟨C,hC,heven⟩ := even_bound he hbasis hP hn hr o htr hrho
  let D := max (6*C) 1
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨D, zero_le_one.trans hD, ?_⟩
  intro n hn'
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : 1 ≤ k := by omega
    rw [show n = 2*k by omega, mul_div_right_comm]
    exact (heven k hk').trans (mul_le_mul_of_nonneg_right
      ((rescale hC hk' (by omega) (show 2*k ≤ 3*k by omega)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity))
  · rw [hk]
    by_cases hk0 : k = 0
    · subst k
      have h0 := odd_bound (e := e) hP o 0
      simp only [mul_zero, zero_add, Nat.cast_one, Real.sqrt_one, div_one,
        pow_zero, pow_one, entry, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq,
        he.norm_eq_one, one_pow, mul_one] at h0 ⊢
      exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) hD)
    have hk' : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hle := (rescale hC hk' (by omega) (show 2*k+1 ≤ 3*k by omega)).trans
      (div_le_div_of_nonneg_right (show 6*C ≤ D from le_max_left _ _) (by positivity))
    refine (odd_bound hP o k).trans ?_
    refine (mul_le_mul_of_nonneg_left (heven k hk') (norm_nonneg _)).trans ?_
    rw [pow_succ, mul_div_right_comm]
    exact (le_of_eq (by ring :
      ‖P‖ * (C / ((k : ℝ) * √k) * ‖P‖^(2*k)) =
        C / ((k : ℝ) * √k) * (‖P‖^(2*k) * ‖P‖))).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))

end HilbertKernel
end RandomWalks
