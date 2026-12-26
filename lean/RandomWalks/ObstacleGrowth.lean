import RandomWalks.ObstaclePotential

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ a r d : ℝ}

def Growth (γ : ℝ) : Prop :=
  (∀ᶠ v : ℝ in atTop, 0 < A.T v) ∧
    Tendsto (fun v : ℝ => log (A.T v)/log v) atTop (𝓝 γ)

lemma growth_bound (hg : A.Growth γ) (hr : γ < 1+r) :
    ∀ᶠ v : ℝ in atTop, A.T v/v ≤ v^r := by
  filter_upwards [hg.1,hg.2.eventually_lt_const hr,eventually_gt_atTop 1] with v ht h hv
  have hp : 0 < v := by linarith
  rw [←log_le_log_iff (by positivity) (by positivity),log_div ht.ne' hp.ne',log_rpow hp]
  linarith only [(div_lt_iff₀ (log_pos hv)).mp h]

lemma growth_lower (hg : A.Growth γ) (ha : 0 < a) (hb : 1 < a*γ) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ) ≤ A.T ((n:ℝ)^a) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => log 4 / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  have he := (hg.2.comp ht).const_mul a
  have hs : ∀ᶠ n : ℕ in atTop, 1 + log 4/log n <
      a*(log (A.T ((n:ℝ)^a))/log ((n:ℝ)^a)) :=
    (tendsto_const_nhds.add hc).eventually_lt he (by simpa using hb)
  filter_upwards [ht.eventually hg.1,hs,eventually_ge_atTop 2] with n h hl hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have hp' := log_pos hp
  rw [log_rpow hn'] at hl
  rw [←log_le_log_iff (by positivity) h,log_mul (by norm_num) hn'.ne']
  field_simp at hl
  linarith

lemma heat_lower (hg : A.Growth γ) (ha : 0 < a) (hb : 1 < a*γ)
    (hr : 0 < r) (hu : γ < 1+r) (hd : 2*(a*(2+r)-1) < d) :
    ∀ᶠ n : ℕ in atTop, 0 < evenPart A.p n ∧ -2*log (evenPart A.p n)/log n < d := by
  obtain ⟨C,hC,h⟩ := A.potential hr (A.growth_bound hg hu)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => 2*log C / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  filter_upwards [ht.eventually h,A.growth_lower hg ha hb,
    hc.eventually_lt_const (sub_pos.mpr hd),eventually_ge_atTop 2] with n hv hn hl he
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx' : (0:ℝ) < n := by linarith
  have hp := log_pos hx
  have hv' : 0 < (n:ℝ)^a := by positivity
  have hs : 0 ≤ evenPart A.p n := A.ret _
  let v := (n:ℝ)^a
  have hw : (n:ℝ) ≤ v^2*(C*v^r)*evenPart A.p n := by
    have hu' := A.lower hv' n hn
    have hz := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (sq_nonneg v)) hs
    linarith only [hn,hu',hz]
  have hs' := pos_of_mul_pos_right (hx'.trans_le hw) (by positivity)
  refine ⟨hs',?_⟩
  have hlog := log_le_log hx' hw
  rw [log_mul (by positivity) hs'.ne',log_mul (by positivity) (by positivity),log_pow,
    log_mul hC.ne' (by positivity),log_rpow hv',log_rpow hx'] at hlog
  norm_num at hlog
  rw [div_lt_iff₀ hp]
  linarith only [hlog,(div_lt_iff₀ hp).mp hl]

lemma heat_upper (hg : A.Growth γ) (hr : 0 < r) (hu : γ < 1+r)
    (hd : d < 2/(1+r)) (hpos : ∀ᶠ n in atTop, 0 < evenPart A.p n) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (evenPart A.p n)/log n := by
  obtain ⟨C,hC,h⟩ := A.potential hr (A.growth_bound hg hu)
  have ha : 0 < 1/(1+r) := by positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/(1+r))) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => 2*log (C+2) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  filter_upwards [ht.eventually h,hpos,hc.eventually_lt_const (sub_pos.mpr hd),
    eventually_ge_atTop 2] with n hv hn hl he
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx' : (0:ℝ) < n := by linarith
  have hp := log_pos hx
  let v := (n:ℝ)^(1/(1+r))
  have hv' : 0 < v := by unfold v; positivity
  have eq : v^r*v = n := by
    rw [←rpow_add_one hv'.ne']
    unfold v
    rw [←rpow_mul hx'.le,add_comm r,one_div,inv_mul_cancel₀ (by positivity),rpow_one]
  have hw : v * evenPart A.p n ≤ C+2 := by
    have hu' := mul_le_mul_of_nonneg_right (A.upper hv' n) hv'.le
    rw [add_mul,div_mul_cancel₀ _ hv'.ne'] at hu'
    have hz := mul_le_mul_of_nonneg_right hv hv'.le
    rw [mul_assoc,eq] at hz
    apply le_of_mul_le_mul_left _ hx'
    linarith only [hu',hz]
  have hlog := log_le_log (mul_pos hv' hn) hw
  rw [log_mul hv'.ne' hn.ne'] at hlog
  unfold v at hlog
  rw [log_rpow hx'] at hlog
  rw [lt_div_iff₀ hp]
  have hl' := (div_lt_iff₀ hp).mp hl
  field_simp at hl' hlog
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+r by positivity)
  linarith only [hl',hlog]

end RandomWalks.Dimension.Obstacle
