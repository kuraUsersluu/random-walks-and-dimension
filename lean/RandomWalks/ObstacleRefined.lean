import RandomWalks.ObstacleBlocks

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ v r θ d : ℝ}

lemma cost_at_time (hv : 0 < v) {n : ℕ} (hn : 0 < n)
    (ht : 0 < θ) (hu : θ < 1) (hr : 1 < r*(1-θ))
    (hh : ∀ k, n ≤ k → evenPart A.p k ≤ (k:ℝ)^(-r)) (hs : Summable A.p)
    (hl : 4*(n:ℝ) ≤ A.T v) :
    (n:ℝ) ≤ 2/(1-√((2:ℝ)^(1-r*(1-θ))))^2 * v * evenPart A.p n ^ θ := by
  let c := 1-√((2:ℝ)^(1-r*(1-θ)))
  have hc : 0 < c := by
    unfold c
    rw [sub_pos,Real.sqrt_lt (by positivity) (by norm_num),one_pow]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx : 0 < A.T v := lt_of_lt_of_le (by positivity) hl
  have ht' := A.cost_blocks (show 0 < v/2 by positivity) hn ht hu hr hh hs
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht'
  have hw : A.T v / 2 ≤ 2*√(v/2*A.T v)*√(evenPart A.p n^θ)/c := by
    unfold c
    linarith only [ht',hl]
  have hy := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hc).mp hw) 2
  have he : 0 ≤ evenPart A.p n := A.ret _
  rw [mul_pow (2*_ : ℝ),mul_pow (2:ℝ),sq_sqrt (by positivity),sq_sqrt (by positivity)] at hy
  change (n:ℝ) ≤ 2/c^2*v*evenPart A.p n^θ
  field_simp
  apply le_of_mul_le_mul_right _ hx
  linarith only [hy,mul_le_mul_of_nonneg_right hl (mul_nonneg hx.le (sq_nonneg c))]

theorem dimension_refined (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    (ht : 0 < θ) (hu : θ < 1) (hr : 1 < r*(1-θ))
    (hh : ∀ᶠ n in atTop, evenPart A.p n ≤ (n:ℝ)^(-r))
    (hd : 1/γ < 1+θ*d) :
    ∀ᶠ n : ℕ in atTop, -2*log (evenPart A.p n)/log n < 2*d := by
  obtain ⟨a,ha,hb⟩ := exists_between hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let c := 1-√((2:ℝ)^(1-r*(1-θ)))
  have hc : 0 < c := by
    unfold c
    rw [sub_pos,Real.sqrt_lt (by positivity) (by norm_num),one_pow]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun n : ℕ => log (2/c^2) / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  have hx : 0 < a := lt_trans (by positivity : 0 < 1/γ) ha
  filter_upwards [A.growth_lower hg hx ((div_lt_iff₀ hγ).mp ha),A.positive_even hg hγ,
    eventually_ge_atTop N,hlim.eventually_lt_const (sub_pos.mpr hb),
    eventually_ge_atTop 2] with n ht' he hn hl hi
  have hz : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hw := A.cost_at_time (by positivity : 0 < (n:ℝ)^a) (by omega : 0 < n)
    ht hu hr (fun k hk => hN k (hn.trans hk)) (A.summable hg hs) ht'
  have hlog := log_le_log hp hw
  change log n ≤ log (2/c^2*(n:ℝ)^a*evenPart A.p n^θ) at hlog
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hp,log_rpow he] at hlog
  rw [div_lt_iff₀ (log_pos hz)]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hlog,(div_lt_iff₀ (log_pos hz)).mp hl]

end RandomWalks.Dimension.Obstacle
