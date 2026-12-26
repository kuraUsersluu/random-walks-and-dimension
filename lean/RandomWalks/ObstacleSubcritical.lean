import RandomWalks.ObstacleTail

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ r d : ℝ}

/-- At a fixed time, use the terminal cap 1/n and absorb the
Cauchy--Schwarz error using a block of late returns. -/
theorem upper_transient (hr : r < 0) {g : ℝ} (hg : 0 ≤ g)
    (n : ℕ) (hn : 2 ≤ n) (hu : A.U n ≤ g)
    (ht : ∀ x : ℝ, n ≤ x → A.T x/x ≤ x^r) :
    (n:ℝ)*evenPart A.p n ≤ (6*(3/(1-(2:ℝ)^r)+1)+9*g)*(n:ℝ)^r := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx := A.cap_tail hr hp ht (2*n)
  have hs := A.deficit hp n
  have hc := A.late_block n hn
  have hy : ‖A.u n‖^2 ≤ g*((n:ℝ)^r*n) := by
    apply (A.max_test n hp).trans
    exact mul_le_mul hu ((div_le_iff₀ hp).mp (ht n le_rfl)) (A.cost n hp) hg
  have hm := sq_nonneg ((n:ℝ)*‖(A.P^n) A.f‖ - 3*‖A.u n‖)
  have hw : 6*(‖(A.P^n) A.f‖*‖A.u n‖) ≤
      (n:ℝ)*evenPart A.p n + 9*g*(n:ℝ)^r := by
    rw [A.even_norm]
    apply le_of_mul_le_mul_left _ hp
    linarith only [hm,hy]
  linarith only [hc,hx,hs,hw]

theorem subcritical_eventual (hg : A.Growth γ) (hpos : ∀ᶠ n in atTop, 0 < evenPart A.p n)
    (hs : γ < 1)
    (hd : d < 2*(2-γ)) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (evenPart A.p n)/log n := by
  have hi : γ-1 < min 0 (1-d/2) := lt_min (by linarith) (by linarith)
  obtain ⟨r,hr,hu⟩ := exists_between hi
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (A.growth_bound hg (show γ < 1+r by linarith))
  let g := ∑' n, A.p n
  have hG : 0 ≤ g := tsum_nonneg A.ret
  let C := 6*(3/(1-(2:ℝ)^r)+1)+9*g
  have hden : 0 < 1-(2:ℝ)^r := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)
  have hC : 0 < C := by unfold C; positivity
  have hc : Tendsto (fun n : ℕ => 2*log C / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  filter_upwards [hpos,
      hc.eventually_lt_const (show 0 < 2*(1-r)-d by linarith),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N),
      eventually_ge_atTop 2] with n hn hl hv he
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx' : (0:ℝ) < n := by linarith
  have hp := log_pos hx
  have hw : (n:ℝ)*evenPart A.p n ≤ C*(n:ℝ)^r :=
    A.upper_transient ha hG n he (A.bounded hg hs n hx') (fun x h => hN x (hv.trans h))
  have hlog := log_le_log (mul_pos hx' hn) hw
  rw [log_mul hx'.ne' hn.ne',log_mul hC.ne' (by positivity),log_rpow hx'] at hlog
  rw [lt_div_iff₀ hp]
  linarith only [hlog,(div_lt_iff₀ hp).mp hl]

theorem subcritical_lower (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    (hd : d < 2*(2-γ)) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (evenPart A.p n)/log n :=
  A.subcritical_eventual hg (A.positive_even hg hγ) hs hd

/-- Bounds for both tails of the sequence defining spectral dimension.
This allows arbitrary oscillations, with the universal upper endpoint
before refinement by the actual lower dimension. -/
theorem subcritical (hg : A.Growth γ) (hγ : 0 < γ) (hs : γ < 1)
    {a b : ℝ} (ha : a < 2*(2-γ)) (hb : 2*(2-γ)/γ < b) :
    ∀ᶠ n : ℕ in atTop, 0 < evenPart A.p n ∧
      -2*log (evenPart A.p n)/log n ∈ Set.Ioo a b := by
  have he : 2*((2+max 0 (γ-1))/γ-1) = 2*(2-γ)/γ := by
    rw [max_eq_left (by linarith)]
    field_simp
    ring
  filter_upwards [A.subcritical_lower hg hγ hs ha,A.dimension_upper hg hγ (he.trans_lt hb)]
    with n h t using ⟨t.1,h,t.2⟩

end RandomWalks.Dimension.Obstacle
