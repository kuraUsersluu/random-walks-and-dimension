import RandomWalks.WeightedKilledHeat

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted

variable {V : Type*} (G : Weighted V) (S : Finset V) (o : V)
  (h : G.Escapes) {v w : ℝ}

include h

lemma start_bound (hw : 0 < w) : G.against S o w 0 ≤ G.cost o w := by
  simp only [against,dot,survival,mul_one]
  exact ((G.cost_sum o h hw).summable.sum_le_tsum S
    (fun x _ => mul_nonneg (G.mpos _).le (G.u_nonneg o h hw _))).trans_eq
      (G.cost_sum o h hw).tsum_eq

lemma end_bound (hv : 0 < v) (j : ℕ) :
    G.against S o v j ≤ G.heatContent S j * G.u o v o := by
  rw [heatContent,G.dot_comm]
  simp only [against,dot,survival,mul_one,sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (G.maximum o h hv x)
    (mul_nonneg (G.mpos _).le (G.survival_nonneg S j x))

variable (hv : 0 < v) (hd : ∀ x, x ∈ S ↔ 0 < G.u o v x)
include hv hd

lemma start_identity : G.against S o v 0 = G.cost o v := by
  simp only [against,dot,survival,mul_one,cost]
  symm
  apply tsum_eq_sum
  intro x hx
  rw [le_antisymm (le_of_not_gt (mt (hd x).mpr hx)) (G.u_nonneg o h hv _),mul_zero]

lemma survival_step (hw : 0 < w) (j : ℕ) :
    G.against S o v j - G.against S o w j ≤ G.heatContent S j / w +
      (G.against S o v (j+1)-G.against S o w (j+1)) := by
  linarith only [G.weak_change S o h hw j,G.exact_change S o h hv hd j,
    div_nonneg (G.heat_nonneg S j) hv.le]

lemma survival_telescope (hw : 0 < w) (n : ℕ) :
    G.cost o v-G.cost o w ≤
      2*(∑ i ∈ range n, G.heatContent S (2*i))/w +
      (G.against S o v (2*n)-G.against S o w (2*n)) := by
  induction n with
  | zero =>
    simp only [mul_zero,sum_range_zero,zero_div,zero_add,
      G.start_identity S o h hv hd]
    exact sub_le_sub le_rfl (G.start_bound S o h hw)
  | succ n ih =>
    have hn := G.survival_step S o h hv hd hw (2*n)
    have hm := G.survival_step S o h hv hd hw (2*n+1)
    have ht := div_le_div_of_nonneg_right (G.heat_anti S (Nat.le_succ (2*n))) hw.le
    rw [sum_range_succ,mul_add,add_div,mul_div_assoc 2 (G.heatContent S (2*n)),Nat.mul_succ]
    linarith only [ih,hn,hm,ht]

/-- The cost increment is measured by survival over a finite interval,
with an endpoint error estimated by the maximal departure density. -/
theorem cost_survival (hw : 0 < w) (n : ℕ) :
    G.cost o v-G.cost o w ≤
      2*(∑ i ∈ range n, G.heatContent S (2*i))/w +
      G.heatContent S (2*n) * G.u o v o := by
  have hp : 0 ≤ G.against S o w (2*n) :=
    G.dot_nonneg S (fun x _ => G.survival_nonneg S _ x) (fun x _ => G.u_nonneg o h hw x)
  exact (G.survival_telescope S o h hv hd hw n).trans
    (add_le_add le_rfl ((sub_le_self _ hp).trans (G.end_bound S o h hv (2*n))))

end RandomWalks.Weighted
