import RandomWalks.WeightedAlternative

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Dimension

variable {V : Type*} (G : Weighted V) (o : V) (h : G.Escapes)
  {K c A : ℝ}

lemma double_scale (ha : 0 < A) :
    Tendsto (fun n : ℕ => (n:ℝ)*A/log (log n)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/log n*A) atTop atTop :=
    Obstacle.near_scale.atTop_mul_const ha
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [log_scale.eventually (eventually_gt_atTop 1)] with n hn
  have hx := log_pos hn
  have he := log_le_sub_one_of_pos (by linarith : 0 < log n)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)

include h

/-- The logarithm of the logarithm in the numerator is essential.
No heat comparison or transitivity is required of the graph. -/
theorem linear_lower (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ᶠ v : ℝ in atTop, c*v ≤ G.cost o v ∧ G.cost o v ≤ K*v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      D*log (log n) ≤ (n:ℝ)*log n*G.density o (2*n) := by
  obtain ⟨a,b,ha,hb,hw⟩ := G.linear_estimate o h hc hk ht
  refine ⟨min 1 b/a,div_pos (lt_min zero_lt_one hb) ha,?_⟩
  filter_upwards [(double_scale ha).eventually hw,
    (tendsto_log_atTop.comp log_scale).eventually (eventually_ge_atTop a),
    log_scale.eventually (eventually_gt_atTop 1),eventually_ge_atTop 1] with n hn he hi hx
  have hp : (0:ℝ) < n := by exact_mod_cast hx
  have hl : 0 < log n := by linarith
  have hu := log_pos hi
  let v := (n:ℝ)*a/log (log n)
  have hv : 0 < v := by unfold v; positivity
  have hs : v ≤ n := by
    unfold v
    exact (div_le_iff₀ hu).mpr (mul_le_mul_of_nonneg_left he hp.le)
  have ht' : min 1 b ≤ v*G.density o (2*n)*log n := by
    rcases hn n with h1|h2
    · have hq : -(n:ℝ)*a/v = -log (log n) := by unfold v; field_simp
      change exp (-(n:ℝ)*a/v) ≤ v*G.density o (2*n) at h1
      rw [hq,exp_neg,exp_log hl,←one_div,div_le_iff₀ hl] at h1
      exact (min_le_left _ _).trans h1
    · exact (min_le_right _ _).trans (h2.trans (mul_le_mul_of_nonneg_left
        (log_le_log hv hs) (mul_nonneg hv.le (G.density_positive o n).le)))
  unfold v at ht'
  field_simp at ht' ⊢
  linarith only [ht']

theorem linear_bounds (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ᶠ v : ℝ in atTop, c*v ≤ G.cost o v ∧ G.cost o v ≤ K*v) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      c₁*log (log n)/((n:ℝ)*log n) ≤ G.density o (2*n) ∧
      G.density o (2*n) ≤ c₂*log (log n)/n := by
  obtain ⟨a,ha,h1⟩ := G.linear_lower o h hc hk ht
  obtain ⟨b,hb,h2⟩ := G.linear_upper o h hk (ht.mono fun _ t => t.2)
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [h1,h2,eventually_ge_atTop 2] with n hl hu hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : (0:ℝ) < n := by linarith
  rw [div_le_iff₀ (mul_pos hx (log_pos hp)),le_div_iff₀ hx]
  constructor <;> linarith only [hl,hu]

end RandomWalks.Weighted
