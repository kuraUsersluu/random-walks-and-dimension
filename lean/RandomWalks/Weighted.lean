import RandomWalks.ObstacleLinear

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks

/-- A graph with strictly positive masses, finite neighbor lists, and
a reversible transition law. Loops are allowed. A zero transition is not
listed as a neighbor. -/
structure Weighted (V : Type*) where
  m : V → ℝ
  nbr : V → Finset V
  p : V → V → ℝ
  mass : ∀ x, 1 ≤ m x
  edge : ∀ x y, y ∈ nbr x → 0 < p x y
  off : ∀ x y, y ∉ nbr x → p x y = 0
  stochastic : ∀ x, ∑ y ∈ nbr x, p x y = 1
  balance : ∀ x y, m x * p x y = m y * p y x

namespace Weighted

variable {V : Type*} (G : Weighted V)

/-- No finite component. This is weaker than irreducibility on an
infinite graph. -/
def Escapes : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, ∃ y ∈ G.nbr x, y ∉ S

def P (f : V → ℝ) (x : V) := ∑ y ∈ G.nbr x, G.p x y * f y

open scoped Classical in
def source (o x : V) := if x = o then 1/G.m o else 0

def prob : ℕ → V → V → ℝ
  | 0, x, y => by classical exact if x=y then 1 else 0
  | n+1, x, y => G.P (fun z => prob n z y) x

lemma mpos (x : V) : 0 < G.m x := zero_lt_one.trans_le (G.mass x)

lemma nonneg (x y : V) : 0 ≤ G.p x y := by
  by_cases h : y ∈ G.nbr x
  · exact (G.edge x y h).le
  · exact (G.off x y h).symm.le

lemma undirected {x y : V} (h : y ∈ G.nbr x) : x ∈ G.nbr y := by
  by_contra he
  have t := mul_pos (G.mpos x) (G.edge x y h)
  rw [G.balance,G.off y x he,mul_zero] at t
  exact lt_irrefl _ t

lemma P_congr {f g : V → ℝ} {x : V} (h : ∀ y ∈ G.nbr x, f y = g y) :
    G.P f x = G.P g x :=
  sum_congr rfl fun y hy => congrArg (G.p x y * ·) (h y hy)

lemma P_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : G.P f x ≤ G.P g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (G.nonneg x y)

lemma P_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ G.P f x :=
  sum_nonneg fun y _ => mul_nonneg (G.nonneg x y) (h y)

lemma P_constant (c : ℝ) (x : V) : G.P (fun _ => c) x = c := by
  rw [P,←sum_mul,G.stochastic,one_mul]

lemma P_sub (f g : V → ℝ) (x : V) :
    G.P (fun y => f y-g y) x = G.P f x-G.P g x := by
  simp only [P,mul_sub,sum_sub_distrib]

lemma P_add (f g : V → ℝ) (x : V) :
    G.P (fun y => f y+g y) x = G.P f x+G.P g x := by
  simp only [P,mul_add,sum_add_distrib]

lemma P_smul (c : ℝ) (f : V → ℝ) (x : V) :
    G.P (fun y => c*f y) x = c*G.P f x := by
  simp only [P,mul_left_comm (G.p x _) c,mul_sum]

lemma P_at {f : V → ℝ} (h : ∀ x, 0 ≤ f x) {x y : V} (hy : y ∈ G.nbr x) :
    G.p x y*f y ≤ G.P f x :=
  single_le_sum (fun z _ => mul_nonneg (G.nonneg x z) (h z)) hy

lemma P_lim {F : ℕ → V → ℝ} {g : V → ℝ}
    (h : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) (x : V) :
    Tendsto (fun n => G.P (F n) x) atTop (𝓝 (G.P g x)) :=
  tendsto_finset_sum _ fun y _ => (h y).const_mul _

lemma reverse_bound {S : Finset V} (x : V) :
    ∑ y ∈ S, G.m y*G.p y x ≤ G.m x := by
  classical
  simp_rw [fun y => G.balance y x]
  rw [←mul_sum]
  apply mul_le_of_le_one_right (G.mpos x).le
  rw [←G.stochastic x]
  calc
    _ = ∑ y ∈ S ∩ G.nbr x, G.p x y := by
      symm
      exact sum_subset inter_subset_left (fun y hy he =>
        G.off x y (fun hz => he (mem_inter.mpr ⟨hy,hz⟩)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => G.nonneg x y)

lemma restrict_sum (S : Finset V) (f : V → ℝ) (x : V)
    (h : ∀ y, y ∈ G.nbr x → y ∉ S → f y = 0) :
    G.P f x = ∑ y ∈ S, G.p x y*f y := by
  classical
  calc
    _ = ∑ y ∈ G.nbr x ∩ S, G.p x y*f y := by
      symm
      apply sum_subset inter_subset_left
      intro y hy he
      rw [h y hy (fun t => he (mem_inter.mpr ⟨hy,t⟩)),mul_zero]
    _ = _ := by
      apply sum_subset inter_subset_right
      intro y hy he
      rw [G.off x y (fun t => he (mem_inter.mpr ⟨t,hy⟩)),zero_mul]

lemma sum_bound {S : Finset V} {f : V → ℝ} (h : ∀ x, 0 ≤ f x)
    (hf : ∀ x ∉ S, f x = 0) :
    ∑ x ∈ S, G.m x * G.P f x ≤ ∑ x ∈ S, G.m x * f x := by
  simp_rw [fun x => G.restrict_sum S f x (fun y _ => hf y),mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (G.reverse_bound x) (h x)

lemma source_nonneg (o x : V) : 0 ≤ G.source o x := by
  rw [source]
  split
  · exact div_nonneg zero_le_one (G.mpos _).le
  · exact le_rfl

lemma source_sum (o : V) (S : Finset V) :
    ∑ x ∈ S, G.m x*G.source o x ≤ 1 := by
  classical
  simp only [source,mul_ite,mul_zero,sum_ite_eq',mul_one_div,
    div_self (G.mpos o).ne']
  split <;> norm_num

end Weighted
end RandomWalks
