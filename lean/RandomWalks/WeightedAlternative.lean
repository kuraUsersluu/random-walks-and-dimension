import RandomWalks.WeightedTwoCaps

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted

variable {V : Type*} (G : Weighted V) (o : V) (h : G.Escapes)
  {K c r A v : ℝ}

lemma exp_bound (ha : 0 < A) (hv : 0 < v) (n : ℕ) :
    exp (-(n:ℝ)*A/v) ≤ (v/(v+A))^n := by
  have hx : 0 < v/(v+A) := by positivity
  rw [←log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
  have ht : -(A/v) ≤ log (v/(v+A)) := by
    have he := log_le_sub_one_of_pos (show 0 < (v+A)/v by positivity)
    rw [log_div (by positivity) hv.ne',add_div,div_self hv.ne'] at he
    rw [log_div hv.ne' (by positivity)]
    linarith only [he]
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)]

include h

lemma linear_alternative (hr : 0 < r) (ha : 0 < A)
    (hC : 16 ≤ c*r*A) (hv : 0 < v) (hs : A ≤ v)
    (ht : c*v ≤ G.cost o v) (hu : G.cost o (r*v) ≤ c*v/4) (n : ℕ) :
    exp (-(n:ℝ)*A/v) ≤ v*G.density o (2*n) ∨
      c/2 ≤ v*G.density o (2*n)*G.u o v o := by
  have hq : v/(v+A) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rcases G.two_caps o h hv (mul_pos hr hv) (by positivity) hq n with hx|hx
  · exact Or.inl ((exp_bound ha hv n).trans hx)
  right
  have he : 2*(v/(1-v/(v+A)))/(r*v) ≤ c*v/4 := by
    rw [show 1-v/(v+A) = A/(v+A) by field_simp; ring]
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_right hC hv.le]
  apply le_of_mul_le_mul_left _ hv
  linarith only [ht,hu,hx,he]

theorem linear_estimate (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ᶠ v : ℝ in atTop, c*v ≤ G.cost o v ∧ G.cost o v ≤ K*v) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ v : ℝ in atTop, ∀ n : ℕ,
      exp (-(n:ℝ)*A/v) ≤ v*G.density o (2*n) ∨ D ≤ v*G.density o (2*n)*log v := by
  let r := c/(4*K)
  have hr : 0 < r := by unfold r; positivity
  let a := 16/(c*r)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨D,hD,hd⟩ := (G.obstacle o h).log_bound hk
    (show ∀ᶠ v in atTop, (G.obstacle o h).T v ≤ K*v from ht.mono fun _ t => t.2)
  have hs : Tendsto (fun v : ℝ => r*v) atTop atTop := tendsto_id.const_mul_atTop hr
  refine ⟨a,c/(2*D),ha,by positivity,?_⟩
  filter_upwards [ht,hs.eventually ht,hd,eventually_ge_atTop a] with v hv hu hx hl
  intro n
  have hp := ha.trans_le hl
  rw [G.obstacle_U o h hp] at hx
  have hw : G.cost o (r*v) ≤ c*v/4 := hu.2.trans_eq (by unfold r; field_simp)
  rcases G.linear_alternative o h (c := c) hr ha (by unfold a; field_simp; exact le_rfl) hp hl hv.1 hw n with hh|hh
  · exact Or.inl hh
  right
  have hz := mul_le_mul_of_nonneg_left hx
    (mul_nonneg hp.le (G.density_positive o n).le)
  rw [div_le_iff₀ (by positivity)]
  change v*G.density o (2*n)*G.u o v o ≤ v*G.density o (2*n)*(D*log v) at hz
  linarith only [hh,hz]

end RandomWalks.Weighted
