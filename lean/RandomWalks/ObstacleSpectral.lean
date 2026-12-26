import RandomWalks.ObstacleGrowth

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ d : ℝ}

/-- This also gives the upper bound for the upper spectral dimension
in the subcritical range, before any use of the lower dimension. -/
theorem dimension_upper (hg : A.Growth γ) (hγ : 0 < γ)
    (hd : 2*((2+max 0 (γ-1))/γ-1) < d) :
    ∀ᶠ n : ℕ in atTop, 0 < evenPart A.p n ∧ -2*log (evenPart A.p n)/log n < d := by
  have hi : max 0 (γ-1) < (d/2+1)*γ-2 := by
    have hx : (2+max 0 (γ-1))/γ < d/2+1 := by linarith
    linarith only [(div_lt_iff₀ hγ).mp hx]
  obtain ⟨r,hr,hu⟩ := exists_between hi
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hr
  have ht : 0 < 2+r := by positivity
  have hi' : 1/γ < (d/2+1)/(2+r) := by
    rw [div_lt_div_iff₀ hγ ht]
    linarith only [hu]
  obtain ⟨a,ha,hb⟩ := exists_between hi'
  exact A.heat_lower hg ((by positivity : 0 < 1/γ).trans ha) ((div_lt_iff₀ hγ).mp ha)
    hp (by linarith) (by linarith only [(lt_div_iff₀ ht).mp hb])

theorem positive_even (hg : A.Growth γ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 0 < evenPart A.p n :=
  (A.dimension_upper hg hγ (lt_add_one _)).mono fun _ h => h.1

theorem dimension_lower (hg : A.Growth γ) (hγ : 1 ≤ γ) (hd : d < 2/γ) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (evenPart A.p n)/log n := by
  have hp : 0 < γ := by linarith
  have hm : max 0 d < 2/γ := max_lt (by positivity) hd
  obtain ⟨c,hc,hc'⟩ := exists_between hm
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hc
  have ht : γ < 2/c := by
    rw [lt_div_iff₀ h0,mul_comm]
    exact (lt_div_iff₀ hp).mp hc'
  apply A.heat_upper hg (show 0 < 2/c-1 by linarith) (by linarith) _
    (A.positive_even hg hp)
  rw [add_sub_cancel,div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact h1

/-- The critical case γ=1 is included even without comparability of
the accumulated returns to a fixed power, or any recurrence assumption. -/
theorem spectral (hg : A.Growth γ) (hγ : 1 ≤ γ) :
    Spectral A.p (2/γ) := by
  have hp : 0 < γ := by linarith
  refine ⟨A.positive_even hg hp,tendsto_order.2 ⟨fun _ h => A.dimension_lower hg hγ h,?_⟩⟩
  intro d hd
  have he : 2*((2+max 0 (γ-1))/γ-1) = 2/γ := by
    rw [max_eq_right (sub_nonneg.mpr hγ)]
    field_simp
    ring
  exact (A.dimension_upper hg hp (he.trans_lt hd)).mono fun _ h => h.2

theorem critical (hg : A.Growth 1) : Spectral A.p 2 := by
  simpa using A.spectral hg le_rfl

end RandomWalks.Dimension.Obstacle
