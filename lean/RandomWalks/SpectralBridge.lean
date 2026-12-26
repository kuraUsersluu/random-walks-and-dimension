import RandomWalks.Moment

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-! Finite spectral expansions and the conditional probability estimate.
Eigenvalues are real and the bridge length is even. The irreducibility
and transitivity hypotheses used to find the spectral data in applications
are replaced by the exact row identities used by the proof. -/
namespace Carne

variable {ι : Type*} {s : Finset ι} {u v x c : ι → ℝ} {k l n r : ℕ}

/-- Use the same spectral variation for the two complementary powers. -/
theorem paired_moments
    (h : ∀ j < r, ∑ i ∈ s, c i * x i ^ j = 0)
    (hc : ∑ i ∈ s, |c i| ≤ 1) (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) :
    |(∑ i ∈ s, c i * x i ^ k) * (∑ i ∈ s, c i * x i ^ l)| ^ n ≤
      tail k r ^ l * tail l r ^ k * (∑ i ∈ s, |c i| * |x i| ^ n) ^ n := by
  have ak := moment_bound h hc hk (show k < n by omega)
  have al := moment_bound h hc hl (show l < n by omega)
  rw [show n-k = l by omega] at ak
  rw [show n-l = k by omega] at al
  rw [abs_mul, mul_pow]
  refine (mul_le_mul ak al (by positivity) (mul_nonneg (pow_nonneg
    (tail_nonneg k r) _) (by positivity))).trans ?_
  rw [mul_mul_mul_comm, ← pow_add, ← hn]

lemma weighted_variation (s : Finset ι) (u v w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, |u i * v i| * w i ≤
      Real.sqrt (∑ i ∈ s, (u i)^2 * w i) * Real.sqrt (∑ i ∈ s, (v i)^2 * w i) := by
  have he (f : ι → ℝ) : ∑ i ∈ s, (|f i| * Real.sqrt (w i))^2 =
      ∑ i ∈ s, (f i)^2 * w i := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw i hi)]
  rw [← he u, ← he v]
  refine le_trans (le_of_eq ?_) (Real.sum_mul_le_sqrt_mul_sqrt s
    (fun i => |u i| * Real.sqrt (w i)) (fun i => |v i| * Real.sqrt (w i)))
  apply sum_congr rfl
  intro i hi
  rw [abs_mul, mul_mul_mul_comm (|u i|) (Real.sqrt (w i)), Real.mul_self_sqrt (hw i hi)]

/-- The diagonal correction is retained for distinct return probabilities. -/
theorem diagonal_bound
    (hu : ∑ i ∈ s, (u i)^2 = 1) (hv : ∑ i ∈ s, (v i)^2 = 1)
    (h : ∀ j < r, ∑ i ∈ s, u i * v i * x i ^ j = 0)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n) :
    |(∑ i ∈ s, u i * v i * x i ^ k) * (∑ i ∈ s, u i * v i * x i ^ l)| ^ n ≤
      tail k r ^ l * tail l r ^ k *
        (Real.sqrt (∑ i ∈ s, (u i)^2 * x i^n) *
         Real.sqrt (∑ i ∈ s, (v i)^2 * x i^n)) ^ n := by
  have hc : ∑ i ∈ s, |u i * v i| ≤ 1 := by
    simpa [hu, hv] using weighted_variation s u v (fun _ => 1) (by simp)
  refine (paired_moments h hc hk hl hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg (tail_nonneg k r) l)
    (pow_nonneg (tail_nonneg l r) k))
  apply pow_le_pow_left₀ (by positivity)
  simpa only [he.pow_abs] using weighted_variation s u v (fun i => |x i|^n)
    (by intros; positivity)

/-- Conditional version when the two diagonal moments agree. -/
theorem bridge_bound {p : ℝ}
    (hu : ∑ i ∈ s, (u i)^2 = 1) (hv : ∑ i ∈ s, (v i)^2 = 1)
    (h : ∀ j < r, ∑ i ∈ s, u i * v i * x i ^ j = 0)
    (hk : 0 < k) (hl : 0 < l) (hn : n = k + l) (he : Even n)
    (hp : 0 < p) (ho : ∑ i ∈ s, (u i)^2 * x i^n = p)
    (ht : ∑ i ∈ s, (v i)^2 * x i^n = p) :
    |(∑ i ∈ s, u i * v i * x i ^ k) * (∑ i ∈ s, u i * v i * x i ^ l) / p| ^ n ≤
      tail k r ^ l * tail l r ^ k := by
  have ha := diagonal_bound hu hv h hk hl hn he
  rw [ho, ht, Real.mul_self_sqrt hp.le] at ha
  rw [abs_div, abs_of_pos hp, div_pow]
  exact (div_le_iff₀ (pow_pos hp n)).mpr ha

end Carne
end RandomWalks
