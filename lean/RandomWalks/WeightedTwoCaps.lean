import RandomWalks.WeightedSurvival

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted

variable {V : Type*} (G : Weighted V) (S : Finset V) {v q : ℝ} {n : ℕ}

/-- Log-convexity propagates a strict growth ratio to the right,
even when earlier entries could be zero. -/
lemma ratio_propagates (hq : 0 < q) (k m : ℕ)
    (h1 : G.heatContent S (2*k)*q < G.heatContent S (2*(k+1)))
    (h2 : v*q^(k+1) < G.heatContent S (2*(k+1))) :
    G.heatContent S (2*(k+m))*q < G.heatContent S (2*(k+m+1)) ∧
      v*q^(k+m+1) < G.heatContent S (2*(k+m+1)) := by
  induction m with
  | zero => exact ⟨h1,h2⟩
  | succ m ih =>
    let i := k+m
    have hp : 0 < G.heatContent S (2*(i+1)) :=
      (mul_nonneg (G.heat_nonneg S (2*i)) hq.le).trans_lt ih.1
    have he : 0 < G.heatContent S (2*i) := hp.trans_le (G.heat_anti S (by omega))
    have hr : G.heatContent S (2*(i+1))*q < G.heatContent S (2*(i+2)) := by
      apply lt_of_mul_lt_mul_left _ he.le
      have ht := mul_lt_mul_of_pos_right ih.1 hp
      change G.heatContent S (2*i)*q*G.heatContent S (2*(i+1)) <
        G.heatContent S (2*(i+1))*G.heatContent S (2*(i+1)) at ht
      linarith only [ht,G.heat_convex S i]
    refine ⟨hr,?_⟩
    rw [pow_succ,←mul_assoc]
    exact (mul_lt_mul_of_pos_right ih.2 hq).trans hr

lemma interpolate_heat (hq : 0 < q) (hm : G.heatContent S 0 ≤ v)
    (he : G.heatContent S (2*n) ≤ v*q^n) (i : ℕ) (hi : i ≤ n) :
    G.heatContent S (2*i) ≤ v*q^i := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    by_contra! ht
    have hd : G.heatContent S (2*i)*q < G.heatContent S (2*(i+1)) := by
      rw [pow_succ,←mul_assoc] at ht
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) hq.le).trans_lt ht
    have hv := (G.ratio_propagates S hq i (n-(i+1)) hd ht).2
    rw [show i+(n-(i+1))+1 = n by omega] at hv
    exact he.not_gt hv

lemma sum_heat (hp : 0 < v) (hq : 0 < q) (hu : q < 1) (hm : G.heatContent S 0 ≤ v)
    (he : G.heatContent S (2*n) ≤ v*q^n) :
    ∑ i ∈ range n, G.heatContent S (2*i) ≤ v/(1-q) := by
  apply (sum_le_sum (fun i hi => G.interpolate_heat S hq hm he i
    (Nat.le_of_lt (mem_range.mp hi)))).trans
  rw [←mul_sum,le_div_iff₀ (sub_pos.mpr hu),mul_assoc]
  apply mul_le_of_le_one_right hp.le
  have ht := geom_sum_mul q n
  linarith only [ht,pow_nonneg hq.le n]

variable (o : V) (h : G.Escapes)
include h

/-- A finite estimate connecting the mean stopping times at two caps
to a *single* return probability. The first alternative costs an
exponential factor in time and the second one a potential factor. -/
theorem two_caps {w : ℝ} (hv : 0 < v) (hw : 0 < w) (hq : 0 < q) (hu : q < 1)
    (n : ℕ) :
    q^n ≤ v*G.density o (2*n) ∨
      G.cost o v-G.cost o w ≤ 2*(v/(1-q))/w + v^2*G.density o (2*n)*G.u o v o := by
  obtain ⟨D,hm,hd⟩ := G.domain o h hv
  have he := G.killed_heat D o h hv hd n
  by_cases ht : G.heatContent D (2*n) ≤ v*q^n
  · right
    rw [←G.heat_zero] at hm
    exact (G.cost_survival D o h hv hd hw n).trans (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (G.sum_heat D hv hq hu hm ht) (by norm_num)) hw.le)
      (mul_le_mul_of_nonneg_right he (G.u_nonneg o h hv o)))
  left
  apply le_of_mul_le_mul_left _ hv
  linarith only [he,lt_of_not_ge ht]

end RandomWalks.Weighted
