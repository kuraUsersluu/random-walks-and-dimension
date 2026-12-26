import RandomWalks.ObstacleRefined

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension

/-- Characterization of finite half spectral dimensions by eventual
bounds and subsequences approaching the two endpoints. -/
structure HalfDimensions (p : Seq) (a b : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < evenPart p n
  low : ∀ x, x < a → ∀ᶠ n : ℕ in atTop, 2*x < -2*log (evenPart p n)/log n
  nearLow : ∀ x, a < x → ∃ᶠ n : ℕ in atTop, -2*log (evenPart p n)/log n < 2*x
  high : ∀ x, b < x → ∀ᶠ n : ℕ in atTop, -2*log (evenPart p n)/log n < 2*x
  nearHigh : ∀ x, x < b → ∃ᶠ n : ℕ in atTop, 2*x < -2*log (evenPart p n)/log n

namespace HalfDimensions

variable {p : Seq} {a b r : ℝ} (h : HalfDimensions p a b)
include h

lemma ordered : a ≤ b := by
  by_contra! ht
  obtain ⟨x,hx,hy⟩ := exists_between ht
  obtain ⟨n,hn,hm⟩ := ((h.low x hy).and (h.high x hx)).exists
  exact not_lt.mpr hn.le hm

lemma polynomial (hr : r < a) :
    ∀ᶠ n in atTop, evenPart p n ≤ (n:ℝ)^(-r) := by
  filter_upwards [h.pos,h.low r hr,eventually_ge_atTop 2] with n hp he hn
  have hz : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : (0:ℝ) < n := by linarith
  rw [←log_le_log_iff hp (by positivity),log_rpow hx]
  linarith only [(lt_div_iff₀ (log_pos hz)).mp he]

omit h in
lemma diagonal (hs : Spectral p (2*a)) : HalfDimensions p a a := by
  refine ⟨hs.1,?_,?_,?_,?_⟩
  · exact fun x hx => hs.2.eventually_const_lt (by linarith)
  · exact fun x hx => (hs.2.eventually_lt_const (show 2*a < 2*x by linarith)).frequently
  · exact fun x hx => hs.2.eventually_lt_const (by linarith)
  · exact fun x hx => (hs.2.eventually_const_lt (show 2*x < 2*a by linarith)).frequently

end HalfDimensions

namespace Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ a b : ℝ}

lemma low_bound (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    (hab : HalfDimensions A.p a b) : 2-γ ≤ a := by
  by_contra! ht
  obtain ⟨x,hx,hy⟩ := exists_between ht
  obtain ⟨n,hn,hm⟩ := ((hab.nearLow x hx).and_eventually
    (A.subcritical_lower hg hγ hs (show 2*x < 2*(2-γ) by linarith))).exists
  exact not_lt.mpr hn.le hm

lemma high_bound (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    (hab : HalfDimensions A.p a b) : b ≤ a*(1-γ)/(γ*(a-1)) := by
  have h := A.low_bound hg hγ hs hab
  have ha : 1 < a := by linarith
  have hp : 0 < a := by linarith
  have hz : 0 < a-1 := by linarith
  by_contra! ht
  obtain ⟨x,hx,hy⟩ := exists_between ht
  have hs' : 0 < 1-γ := sub_pos.mpr hs
  have hx' : 0 < x := lt_trans (by positivity : 0 < a*(1-γ)/(γ*(a-1))) hx
  have hi : (1/γ-1)/x < (a-1)/a := by
    rw [div_lt_div_iff₀ hx' hp]
    field_simp
    linarith only [(div_lt_iff₀ (by positivity : 0 < γ*(a-1))).mp hx]
  obtain ⟨θ,ht,hu⟩ := exists_between hi
  have hm : 1 < 1/γ := (one_lt_div hγ).mpr hs
  have hm' : 0 < 1/γ-1 := sub_pos.mpr hm
  have hθ : 0 < θ := lt_trans (by positivity : 0 < (1/γ-1)/x) ht
  have hθ' : θ < 1 := hu.trans ((div_lt_one hp).mpr (by linarith))
  have h1 : 0 < 1-θ := sub_pos.mpr hθ'
  have hi' : 1/(1-θ) < a := (div_lt_iff₀ h1).mpr
    (by linarith only [(lt_div_iff₀ hp).mp hu])
  obtain ⟨r,hr,hr'⟩ := exists_between hi'
  have hw := A.dimension_refined hg hγ hs hθ hθ' ((div_lt_iff₀ h1).mp hr)
    (hab.polynomial hr') (show 1/γ < 1+θ*x by linarith only [(div_lt_iff₀ hx').mp ht])
  obtain ⟨n,hn,hm'⟩ := ((hab.nearHigh x hy).and_eventually hw).exists
  exact not_lt.mpr hn.le hm'

/-- The full necessary region for finite half dimensions and 0<γ<1. -/
theorem region (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    (hab : HalfDimensions A.p a b) :
    2-γ ≤ a ∧ a ≤ 1/γ ∧ a ≤ b ∧ b ≤ a*(1-γ)/(γ*(a-1)) := by
  have ha := A.low_bound hg hγ hs hab
  have hb := A.high_bound hg hγ hs hab
  refine ⟨ha,?_,hab.ordered,hb⟩
  have hp : 0 < a := by linarith
  have hz : 0 < a-1 := by linarith
  have he := (le_div_iff₀ (by positivity : 0 < γ*(a-1))).mp (hab.ordered.trans hb)
  rw [le_div_iff₀ hγ]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

theorem interval (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    {d : ℝ} (hd : Spectral A.p d) : 4-2*γ ≤ d ∧ d ≤ 2/γ := by
  have h : Spectral A.p (2*(d/2)) := by rwa [show 2*(d/2) = d by ring]
  obtain ⟨hl,hu,_⟩ := A.region hg hγ hs (HalfDimensions.diagonal h)
  constructor
  · linarith only [hl]
  · rw [le_div_iff₀ hγ]
    linarith only [(le_div_iff₀ hγ).mp hu]

end Obstacle
end RandomWalks.Dimension
