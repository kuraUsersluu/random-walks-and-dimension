import RandomWalks.WeightedKilled

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Counting Counting.L2

variable {V : Type*} (G : Weighted V) (S : Finset V) (o : V)
  (h : G.Escapes) {v w : ℝ}

def against (v : ℝ) (j : ℕ) := G.dot S (G.survival S j) (G.u o v)

lemma killed_comparison (n j : ℕ) :
    G.dot S (G.survival S (j+n)) (G.source o) ≤
      G.dot S (G.survival S j) (G.read ((G.op^n) (G.start o))) := by
  induction n generalizing j with
  | zero => simp [G.read_start]
  | succ n ih =>
    rw [show j+(n+1)=j+1+n by omega,pow_succ',ContinuousLinearMap.mul_apply,G.read_op]
    apply (ih (j+1)).trans
    change G.dot S (G.Q S (G.survival S j)) _ ≤ _
    rw [G.dot_Q]
    apply G.dot_mono S (fun x _ => G.survival_nonneg S j x)
    intro x _
    apply G.kill_le
    intro y
    rw [G.prob_read]
    exact div_nonneg (G.prob_nonneg _ _ _) (G.mpos _).le

lemma weighted_partial (f : L2 V) : G.dot S (G.read f) (G.read f) ≤ ‖f‖^2 := by
  rw [L2.norm_sq]
  refine le_trans ?_ ((summable_sq f).sum_le_tsum S (fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro x _
  rw [G.norm_weight,mul_assoc,sq]

lemma dot_change (f : V → ℝ) (j : ℕ) :
    G.dot S (G.survival S j) f - G.dot S (G.survival S (j+1)) f =
      ∑ x ∈ S, G.m x * G.survival S j x * (f x-G.Q S f x) := by
  change _ - G.dot S (G.Q S (G.survival S j)) f = _
  rw [G.dot_Q]
  simp only [dot,mul_sub,sum_sub_distrib]

include h

lemma weak_change (hw : 0 < w) (j : ℕ) :
    G.dot S (G.survival S j) (G.source o) - G.heatContent S j / w ≤
      G.against S o w j - G.against S o w (j+1) := by
  rw [against,against,G.dot_change,heatContent,G.dot_comm S (G.survival S 0)]
  simp only [dot,survival,mul_one,sum_div,←sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have ht := (G.terminal_bounds o h hw x).2
  unfold terminal at ht
  have he : G.source o x-1/w ≤ G.u o w x-G.Q S (G.u o w) x := by
    linarith only [ht,G.kill_le S (G.u_nonneg o h hw) x]
  have hz := mul_le_mul_of_nonneg_left he
    (mul_nonneg (G.mpos x).le (G.survival_nonneg S j x))
  rwa [mul_sub,←mul_div_assoc,mul_one] at hz

variable (hv : 0 < v) (hd : ∀ x, x ∈ S ↔ 0 < G.u o v x)
include hv hd

lemma exact_change (j : ℕ) :
    G.dot S (G.survival S j) (G.source o) - G.heatContent S j / v =
      G.against S o v j - G.against S o v (j+1) := by
  rw [against,against,G.dot_change,heatContent,G.dot_comm S (G.survival S 0)]
  simp only [dot,survival,mul_one,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have ht := G.filled o h hv ((hd x).mp hx)
  rw [terminal,G.restrict_sum S _ x (fun y _ hy =>
    le_antisymm (le_of_not_gt (mt (hd y).mpr hy)) (G.u_nonneg o h hv y))] at ht
  have he : G.u o v x - G.Q S (G.u o v) x = G.source o x-1/v := by
    unfold Q
    linarith only [ht]
  rw [he,mul_sub,←mul_div_assoc,mul_one]

theorem killed_heat (n : ℕ) :
    G.heatContent S (2*n) ≤ v^2 * G.density o (2*n) := by
  let f := G.read ((G.op^n) (G.start o))
  have he := G.exact_change S o h hv hd (2*n)
  have hy : G.against S o v (2*n+1) ≤ G.against S o v (2*n) := by
    rw [against,against,G.dot_comm,G.dot_comm S (G.survival S (2*n))]
    exact G.dot_mono S (fun x _ => G.u_nonneg o h hv x)
      (fun x _ => G.survival_anti S x (Nat.le_succ _))
  have hl : G.heatContent S (2*n)/v ≤ G.dot S (G.survival S n) f := by
    have ht := G.killed_comparison S o n n
    rw [←two_mul] at ht
    exact le_trans (by linarith only [he,hy]) ht
  rw [G.density_even]
  have hs := G.dot_cauchy S (G.survival S n) f
  rw [G.heat_dot,←two_mul] at hs
  rcases (G.heat_nonneg S (2*n)).eq_or_lt with hx|hx
  · rw [←hx]
    positivity
  have ht := (pow_le_pow_left₀ (div_nonneg hx.le hv.le) hl 2).trans
    (hs.trans (mul_le_mul_of_nonneg_left (G.weighted_partial S _) hx.le))
  rw [div_pow,div_le_iff₀ (by positivity)] at ht
  apply le_of_mul_le_mul_left _ hx
  linarith only [ht]

end RandomWalks.Weighted
