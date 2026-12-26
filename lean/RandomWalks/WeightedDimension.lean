import RandomWalks.WeightedObstacle

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Counting Counting.L2 Dimension

variable {V : Type*} (G : Weighted V) (o : V)

/-- A version of the diagonal power estimates for the genuine walk,
normalized by the mass of its starting vertex. -/
lemma density_even (n : ℕ) :
    G.density o (2*n) = ‖(G.op^n) (G.start o)‖^2 := by
  rw [←G.density_eq,←real_inner_self_eq_norm_sq,
    (HilbertKernel.symm_pow G.symmetric n).apply_clm,
    ←ContinuousLinearMap.mul_apply,←pow_add,two_mul,real_inner_comm]

lemma nonzero_column (n : ℕ) : ∃ x, 0 < G.prob n x o := by
  induction n with
  | zero => exact ⟨o,by simp [prob]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ : (G.nbr x).Nonempty := by
      by_contra he
      have h := G.stochastic x
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h
      exact zero_ne_one h
    refine ⟨y,?_⟩
    rw [prob]
    exact (mul_pos (G.edge y x (G.undirected hy)) hx).trans_le
      (G.P_at (fun z => G.prob_nonneg n z o) (G.undirected hy))

lemma density_positive (n : ℕ) : 0 < evenPart (G.density o) n := by
  rw [evenPart,G.density_even]
  apply pow_pos
  rw [norm_pos_iff]
  intro he
  obtain ⟨x,hx⟩ := G.nonzero_column o n
  have ht := G.prob_read o n x
  rw [he,read,zero_apply,zero_div] at ht
  exact (div_pos hx (G.mpos o)).ne ht

variable (h : G.Escapes) {γ a b d : ℝ}
include h

theorem cost_positive : ∀ᶠ v in atTop, 0 < G.cost o v := by
  filter_upwards [eventually_gt_atTop (G.m o)] with v hv
  have hp := (G.mpos o).trans hv
  have hi : 0 < G.u o v o := by
    rw [G.fixed o h hp o]
    apply lt_max_of_lt_right
    rw [source,if_pos rfl]
    have hw := G.P_nonneg (G.u_nonneg o h hp) o
    linarith only [hw,one_div_lt_one_div_of_lt (G.mpos o) hv]
  exact (mul_pos (G.mpos o) hi).trans_le
    (((G.cost_sum o h hp).summable.le_tsum o (fun x _ =>
      mul_nonneg (G.mpos x).le (G.u_nonneg o h hp x))).trans_eq (G.cost_sum o h hp).tsum_eq)

theorem cost_growth
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop (𝓝 γ)) :
    (G.obstacle o h).Growth γ := ⟨G.cost_positive o h,hg⟩

theorem spectral
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop (𝓝 γ)) (hγ : 1 ≤ γ) :
    Spectral (G.density o) (2/γ) := by
  rw [←G.obstacle_p o h]
  exact (G.obstacle o h).spectral (G.cost_growth o h hg) hγ

theorem infinite_growth
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop atTop) :
    Spectral (G.density o) 0 := by
  rw [←G.obstacle_p o h]
  exact (G.obstacle o h).infinite_growth hg

theorem zero_growth
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop (𝓝 0)) (hd : d < 4) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (G.density o (2*n))/log n := by
  have he : ∀ᶠ n in atTop, 0 < evenPart (G.obstacle o h).p n := by
    rw [G.obstacle_p o h]
    exact Eventually.of_forall (G.density_positive o)
  have ht := (G.obstacle o h).zero_growth (G.cost_growth o h hg) he hd
  rw [G.obstacle_p o h] at ht
  exact ht

theorem region
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop (𝓝 γ))
    (hγ : 0 < γ) (hs : γ < 1) (hab : HalfDimensions (G.density o) a b) :
    2-γ ≤ a ∧ a ≤ 1/γ ∧ a ≤ b ∧ b ≤ a*(1-γ)/(γ*(a-1)) := by
  rw [←G.obstacle_p o h] at hab
  exact (G.obstacle o h).region (G.cost_growth o h hg) hγ hs hab

theorem interval
    (hg : Tendsto (fun v : ℝ => log (G.cost o v)/log v) atTop (𝓝 γ))
    (hγ : 0 < γ) (hs : γ < 1) (hd : Spectral (G.density o) d) :
    4-2*γ ≤ d ∧ d ≤ 2/γ := by
  rw [←G.obstacle_p o h] at hd
  exact (G.obstacle o h).interval (G.cost_growth o h hg) hγ hs hd

theorem linear_upper {K : ℝ} (hk : 0 < K)
    (ht : ∀ᶠ x : ℝ in atTop, G.cost o x ≤ K*x) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*G.density o (2*n) ≤ D*log (log n) := by
  have hu := (G.obstacle o h).linear_upper hk ht
  rw [G.obstacle_p o h] at hu
  exact hu

end RandomWalks.Weighted
