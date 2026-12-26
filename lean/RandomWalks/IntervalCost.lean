import RandomWalks.IntervalDrop

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2
namespace Interval
open ReturnTail

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N L j : ℕ} {δ M : ℝ} {a : Seq}

/-- A finite sum of return columns with the terminal weight at z. -/
def cost (D : L2 U →L[ℝ] L2 U) (f : L2 U) (z : U) (I : Finset ℕ) : L2 U :=
  val f z • ∑ i ∈ I, (D^i) (delta z)

lemma cost_at (D : L2 U →L[ℝ] L2 U) (f : L2 U) (z x : U) (I : Finset ℕ) :
    val (cost D f z I) x = val f z * ∑ i ∈ I, H D i x z := by
  rw [cost,smul_apply,←inner_delta _ x,inner_sum]
  rfl

lemma cost_succ (D : L2 U →L[ℝ] L2 U) (f : L2 U) (z : U) (n : ℕ) :
    cost D f z (range (n+2)) = D (cost D f z (range (n+1))) + val f z • delta z := by
  rw [cost,cost,sum_range_succ',map_smul,map_sum,smul_add,pow_zero,ContinuousLinearMap.one_apply]
  simp only [pow_succ' D,ContinuousLinearMap.mul_apply]

def shifted (L N j : ℕ) : Finset ℕ := (Ico L (N+1)).image (fun i => i-j)

lemma shift_inj (h : j ≤ L) :
    Set.InjOn (fun i : ℕ => i-j) (Ico L (N+1) : Set ℕ) := by
  intro i hi k hk he
  have := (mem_Ico.mp hi).1
  have := (mem_Ico.mp hk).1
  dsimp at he
  omega

lemma cost_step (D : L2 U →L[ℝ] L2 U) (f : L2 U) (z : U) (h : j < L) :
    cost D f z (shifted L N j) = D (cost D f z (shifted L N (j+1))) := by
  rw [cost,cost,shifted,shifted,sum_image (shift_inj h.le),sum_image (shift_inj h),
    map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := (mem_Ico.mp hi).1
  rw [show i-j = i-(j+1)+1 by omega,pow_succ',ContinuousLinearMap.mul_apply]

namespace Window
variable (w : Window D N δ M)
    (hd : ∀ x y, 0 ≤ H D 1 x y) (ha : ∀ i, 0 ≤ a i)
    (hbound : ∀ i x y, H D i x y ≤ a i)

include hd in
lemma cost_nonneg (z x : U) (I : Finset ℕ) :
    0 ≤ val (cost D w.f z I) x := by
  rw [cost_at]
  exact mul_nonneg (w.nonneg_f _) (sum_nonneg fun i _ => H_nonneg hd i _ _)

include hd ha hbound

/-- First-hit estimate. At the target use the diagonal bound, and
away from the target advance one step with the remaining endpoint. -/
lemma total_cost {n : ℕ} (hn : n ≤ N) (z x : U) :
    val (cost D w.f z (range (n+1))) x ≤ cumul a N * val ((D^n) w.F) x := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x = z
    · subst x
      rw [cost_at,mul_comm]
      have t : (∑ i ∈ range (0+1), H D i z z) ≤ cumul a N :=
        (sum_le_sum fun i _ => hbound i z z).trans (cumul_mono ha hn)
      exact mul_le_mul t (w.dom _ hn z) (w.nonneg_f _) (cumul_nonneg ha N)
    · rw [cost_at,sum_range_one,H,HilbertKernel.entry,pow_zero,ContinuousLinearMap.one_apply,
        orthonormal_iff_ite.mp (orthonormal U),if_neg hx,mul_zero]
      exact mul_nonneg (cumul_nonneg ha N) (w.nonneg x)
  | succ n ih =>
    by_cases hx : x = z
    · subst x
      rw [cost_at,mul_comm]
      have t : (∑ i ∈ range (n+1+1), H D i z z) ≤ cumul a N :=
        (sum_le_sum fun i _ => hbound i z z).trans (cumul_mono ha hn)
      exact mul_le_mul t (w.dom _ hn z) (w.nonneg_f _) (cumul_nonneg ha N)
    · have t := action_mono hd (u := cost D w.f z (range (n+1)))
        (v := cumul a N • (D^n) w.F) (fun y => ih (by omega) y) x
      rw [map_smul,smul_apply] at t
      rw [cost_succ,add_apply,smul_apply,← inner_delta (delta z) x,
        orthonormal_iff_ite.mp (orthonormal U),if_neg hx,mul_zero,add_zero,
        pow_succ' D,ContinuousLinearMap.mul_apply]
      exact t

theorem cost_bound (z x : U) :
    val (cost D w.f z (shifted L N j)) x ≤ cumul a N * val ((D^(N-j)) w.F) x := by
  apply le_trans _ (w.total_cost hd ha hbound (Nat.sub_le N j) z x)
  rw [cost_at,cost_at]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => H_nonneg hd i _ _)) (w.nonneg_f _)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  rw [mem_Ico] at hk
  rw [mem_range]
  omega

end Window
end Interval
end Counting
end RandomWalks
