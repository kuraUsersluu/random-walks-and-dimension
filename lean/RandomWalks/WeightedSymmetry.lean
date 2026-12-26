import RandomWalks.WeightedOperator

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Counting Counting.L2

variable {V : Type*} (G : Weighted V)

lemma delta_entry (x y : V) :
    val (G.op (delta y)) x = √(G.m x)*G.p x y/√(G.m y) := by
  classical
  rw [op_val,P]
  simp only [read,delta,ofFun_val,ite_div,zero_div,mul_ite,mul_zero,sum_ite_eq']
  split
  · simp [div_eq_mul_inv,mul_assoc]
  · rename_i h
    rw [G.off x y h]
    simp

lemma symm_entry (x y : V) : val (G.op (delta y)) x = val (G.op (delta x)) y := by
  rw [G.delta_entry,G.delta_entry]
  have hx := sqrt_pos.mpr (G.mpos x)
  have hy := sqrt_pos.mpr (G.mpos y)
  rw [div_eq_div_iff hy.ne' hx.ne',mul_right_comm,mul_right_comm _ (G.p y x),
    ←sq,←sq,sq_sqrt (G.mpos x).le,sq_sqrt (G.mpos y).le,G.balance]

lemma symm_one (g : L2 V) (x : V) : ⟪g,G.op (delta x)⟫ = val (G.op g) x := by
  have h := (innerSL ℝ (delta x)).hasSum (G.op.hasSum (expansion g))
  simp only [map_smul,innerSL_apply_apply,inner_delta,smul_eq_mul] at h
  rw [inner_eq,←h.tsum_eq]
  exact tsum_congr fun y => congrArg (val g y * ·) (G.symm_entry y x)

lemma symmetric : G.op.IsSymmetric := by
  intro f g
  change ⟪G.op f,g⟫ = ⟪f,G.op g⟫
  have h := (innerSL ℝ f).hasSum (G.op.hasSum (expansion g))
  simp only [map_smul,innerSL_apply_apply,inner_delta,smul_eq_mul,G.symm_one] at h
  rw [inner_eq,←h.tsum_eq]
  exact tsum_congr fun _ => mul_comm _ _

lemma inner_val (g : L2 V) (o : V) :
    ⟪(1/√(G.m o)) • delta o,g⟫ = G.read g o := by
  rw [real_inner_smul_left,inner_delta,read,one_div,inv_mul_eq_div]

def start (o : V) := (1/√(G.m o)) • delta o

lemma read_start (o : V) : G.read (G.start o) = G.source o := by
  classical
  ext x
  by_cases hx : x = o
  · subst x
    simp only [read,start,smul_apply,delta,ofFun_val,if_true,source,mul_one,div_div,
      ←sq,sq_sqrt (G.mpos o).le]
  · simp [read,start,delta,source,hx]

def density (o : V) (n : ℕ) := G.prob n o o / G.m o

lemma prob_read (o : V) (n : ℕ) (x : V) :
    G.read ((G.op^n) (G.start o)) x = G.prob n x o / G.m o := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply,G.read_start,source,prob]
    split <;> simp_all
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,G.read_op,prob]
    simp only [P,ih,←mul_div_assoc,←sum_div]

lemma density_eq (o : V) (n : ℕ) :
    ⟪(G.op^n) (G.start o),G.start o⟫ = G.density o n := by
  rw [real_inner_comm,density,←G.prob_read]
  exact G.inner_val _ o

lemma prob_nonneg (n : ℕ) (x y : V) : 0 ≤ G.prob n x y := by
  induction n generalizing x with
  | zero =>
    rw [prob]
    split <;> norm_num
  | succ n ih =>
    rw [prob]
    exact G.P_nonneg ih _

lemma bound_iterate {g : L2 V} {c : ℝ} (hg : ∀ x, G.read g x ∈ Set.Icc 0 c)
    (o : V) (n : ℕ) :
    ⟪(G.op^n) (G.start o),g⟫ ∈ Set.Icc 0 c := by
  rw [(HilbertKernel.symm_pow G.symmetric n).apply_clm]
  change ⟪(1/√(G.m o)) • delta o,(G.op^n) g⟫ ∈ Set.Icc 0 c
  rw [G.inner_val]
  induction n generalizing o with
  | zero => simpa using hg o
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,G.read_op]
    exact ⟨G.P_nonneg (fun x => (ih x).1) o,
      (G.P_mono (g := fun _ => c) (fun x => (ih x).2) o).trans_eq (G.P_constant _ _)⟩

end RandomWalks.Weighted
