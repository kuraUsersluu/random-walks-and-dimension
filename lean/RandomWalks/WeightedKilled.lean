import RandomWalks.WeightedDimension

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted

variable {V : Type*} (G : Weighted V) (S : Finset V)

/-- Killed transition. Only values on S matter in the pairing. -/
def Q (f : V → ℝ) (x : V) := ∑ y ∈ S, G.p x y*f y
def dot (f g : V → ℝ) := ∑ x ∈ S, G.m x*f x*g x

def survival : ℕ → V → ℝ
  | 0, _ => 1
  | n+1, x => G.Q S (survival n) x

def heatContent (n : ℕ) := G.dot S (G.survival S 0) (G.survival S n)

lemma dot_comm (f g : V → ℝ) : G.dot S f g = G.dot S g f := by
  unfold dot
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma dot_Q (f g : V → ℝ) : G.dot S (G.Q S f) g = G.dot S f (G.Q S g) := by
  simp only [dot,Q,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [←mul_assoc (G.m x),G.balance x y]
  ring

lemma dot_nonneg {f g : V → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) (hg : ∀ x ∈ S, 0 ≤ g x) :
    0 ≤ G.dot S f g := sum_nonneg fun x hx =>
  mul_nonneg (mul_nonneg (G.mpos x).le (hf x hx)) (hg x hx)

lemma dot_mono {f g u : V → ℝ} (hu : ∀ x ∈ S, 0 ≤ u x)
    (h : ∀ x ∈ S, f x ≤ g x) :
    G.dot S u f ≤ G.dot S u g := sum_le_sum fun x hx =>
  mul_le_mul_of_nonneg_left (h x hx) (mul_nonneg (G.mpos x).le (hu x hx))

lemma dot_cauchy (f g : V → ℝ) :
    G.dot S f g ^ 2 ≤ G.dot S f f * G.dot S g g := by
  let t := fun (f : V → ℝ) x => √(G.m x)*f x
  have he (f g : V → ℝ) : G.dot S f g = ∑ x ∈ S, t f x*t g x := by
    apply sum_congr rfl
    intro x _
    unfold t
    rw [mul_mul_mul_comm (√(G.m x)),←sq,sq_sqrt (G.mpos x).le,mul_assoc]
  rw [he,he,he]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq S (t f) (t g)

lemma Q_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ G.Q S f x :=
  sum_nonneg fun y _ => mul_nonneg (G.nonneg x y) (h y)

lemma Q_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : G.Q S f x ≤ G.Q S g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (G.nonneg x y)

lemma kill_le {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (x : V) : G.Q S f x ≤ G.P f x := by
  classical
  rw [G.restrict_sum (S ∪ G.nbr x) f x
    (fun y hy he => (he (mem_union.mpr (Or.inr hy))).elim)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun y _ _ => mul_nonneg (G.nonneg x y) (h y))

lemma survival_nonneg (n : ℕ) (x : V) : 0 ≤ G.survival S n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih => exact G.Q_nonneg S ih x

lemma survival_anti (x : V) : Antitone (fun n => G.survival S n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero =>
    exact (G.kill_le S (f := fun _ => 1) (fun _ => zero_le_one) x).trans_eq
      (G.P_constant _ _)
  | succ n ih => exact G.Q_mono S (f := G.survival S (n+1)) (g := G.survival S n) ih x

lemma heat_dot (a b : ℕ) :
    G.dot S (G.survival S a) (G.survival S b) = G.heatContent S (a+b) := by
  induction a generalizing b with
  | zero => rw [zero_add]; rfl
  | succ a ih =>
    change G.dot S (G.Q S (G.survival S a)) _ = _
    rw [G.dot_Q,Nat.succ_add,←Nat.add_succ]
    exact ih (b+1)

lemma heat_zero : G.heatContent S 0 = ∑ x ∈ S, G.m x := by
  simp [heatContent,dot,survival]

lemma heat_nonneg (n : ℕ) : 0 ≤ G.heatContent S n :=
  G.dot_nonneg S (fun x _ => G.survival_nonneg S 0 x) (fun x _ => G.survival_nonneg S n x)

lemma heat_anti : Antitone (G.heatContent S) :=
  fun _ _ h => G.dot_mono S (fun x _ => G.survival_nonneg S 0 x)
    (fun x _ => G.survival_anti S x h)

lemma heat_convex (n : ℕ) :
    G.heatContent S (2*(n+1)) ^ 2 ≤ G.heatContent S (2*n)*G.heatContent S (2*(n+2)) := by
  have h := G.dot_cauchy S (G.survival S n) (G.survival S (n+2))
  rw [G.heat_dot,G.heat_dot,G.heat_dot] at h
  rwa [show n+(n+2) = 2*(n+1) by omega,←two_mul,←two_mul] at h

end RandomWalks.Weighted
