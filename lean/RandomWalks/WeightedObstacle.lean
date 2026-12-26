import RandomWalks.WeightedSymmetry

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Counting Counting.L2 Dimension

variable {V : Type*} (G : Weighted V) (o : V) (h : G.Escapes) {v w : ℝ}

include h

lemma u_square (hv : 0 < v) : Summable (fun x => G.m x*G.u o v x ^ 2) := by
  obtain ⟨S,_,hS⟩ := G.domain o h hv
  refine (hasSum_sum_of_ne_finset_zero (s := S) ?_).summable
  intro x hx
  rw [le_antisymm (le_of_not_gt (mt (hS x).mpr hx)) (G.u_nonneg o h hv _)]
  simp

def departures (v : ℝ) : L2 V :=
  if hv : 0 < v then G.lift _ (G.u_square o h hv) else 0

lemma read_departures (hv : 0 < v) : G.read (G.departures o h v) = G.u o v := by
  rw [departures,dif_pos hv,G.read_lift]

lemma read_stopped (hv : 0 < v) :
    G.read (G.start o-G.departures o h v+G.op (G.departures o h v)) =
      G.terminal o v := by
  ext x
  have he (a b c : L2 V) :
      G.read (a-b+c) x = G.read a x-G.read b x+G.read c x := by
    change (val a x-val b x+val c x)/√(G.m x) = _
    rw [add_div,sub_div]
    rfl
  rw [he,G.read_op,G.read_departures o h hv,G.read_start,terminal]
  ring

lemma mean_nonneg (hv : 0 < v) : 0 ≤ G.cost o v :=
  (G.cost_sum o h hv).nonneg (fun x => mul_nonneg (G.mpos x).le (G.u_nonneg o h hv x))

lemma max_test (hv : 0 < v) :
    ‖G.departures o h v‖^2 ≤
      ⟪G.start o,G.departures o h v⟫ * G.cost o v := by
  rw [L2.norm_sq,start,G.inner_val,G.read_departures o h hv]
  have hs := summable_sq (G.departures o h v)
  simp_rw [G.norm_weight,G.read_departures o h hv] at hs ⊢
  rw [cost,←tsum_mul_left]
  apply hs.tsum_le_tsum _ ((G.cost_sum o h hv).summable.mul_left _)
  intro x
  have hx := mul_le_mul_of_nonneg_right (G.maximum o h hv x)
    (mul_nonneg (G.mpos x).le (G.u_nonneg o h hv x))
  linarith only [hx]

lemma test_cap (hv : 0 < v) (hw : 0 < w) :
    ⟪G.departures o h w,G.start o-G.departures o h v+G.op (G.departures o h v)⟫ ≤
      G.cost o w / v := by
  have hs := summable_pair (G.departures o h w)
    (G.start o-G.departures o h v+G.op (G.departures o h v))
  rw [inner_eq,cost,←tsum_div_const]
  simp_rw [G.inner_weight,G.read_departures o h hw,G.read_stopped o h hv] at hs ⊢
  apply hs.tsum_le_tsum _ ((G.cost_sum o h hw).summable.div_const _)
  intro x
  have hx := mul_le_mul_of_nonneg_left (G.terminal_bounds o h hv x).2
    (mul_nonneg (G.mpos x).le (G.u_nonneg o h hw x))
  rwa [←mul_div_assoc,mul_one] at hx

lemma test_eq (hv : 0 < v) :
    ⟪G.departures o h v,G.start o-G.departures o h v+G.op (G.departures o h v)⟫ =
      G.cost o v / v := by
  rw [inner_eq,cost,←tsum_div_const]
  apply tsum_congr
  intro x
  rw [G.inner_weight,G.read_departures o h hv,G.read_stopped o h hv]
  rcases (G.u_nonneg o h hv x).eq_or_lt with hx|hx
  · simp [←hx]
  · rw [G.filled o h hv hx,←mul_div_assoc,mul_one]

/-- All tests derived from the graph and the filling iteration. -/
def obstacle : Obstacle (L2 V) where
  P := G.op
  f := G.start o
  u := G.departures o h
  T := G.cost o
  symm := G.symmetric
  contract := G.norm_op
  ret n := by
    rw [G.density_eq,density]
    exact div_nonneg (G.prob_nonneg n o o) (G.mpos o).le
  cost _ hv := G.mean_nonneg o h hv
  max_test _ hv := G.max_test o h hv
  dep v hv n := by
    apply (G.bound_iterate (g := G.departures o h v) (c := G.u o v o) _ o n).1
    rw [G.read_departures o h hv]
    exact fun x => ⟨G.u_nonneg o h hv x,G.maximum o h hv x⟩
  cap v hv n := by
    apply G.bound_iterate _ o n
    rw [G.read_stopped o h hv]
    exact G.terminal_bounds o h hv
  test _ hv _ hw := G.test_cap o h hv hw
  filled _ hv := G.test_eq o h hv

lemma obstacle_p : (G.obstacle o h).p = G.density o :=
  funext (G.density_eq o)

lemma obstacle_U (hv : 0 < v) : (G.obstacle o h).U v = G.u o v o := by
  change ⟪G.start o,G.departures o h v⟫ = _
  rw [start,G.inner_val,G.read_departures o h hv]

end RandomWalks.Weighted
