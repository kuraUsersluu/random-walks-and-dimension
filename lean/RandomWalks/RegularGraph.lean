import RandomWalks.CountingKernel

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting

/-- An undirected locally finite graph, given by its finite neighbor
sets. A loop, if present, counts as one neighbor. -/
structure RegularGraph (V : Type*) where
  nbr : V → Finset V
  deg : ℕ
  positive : 0 < deg
  regular : ∀ x, (nbr x).card = deg
  undirected : ∀ x y, y ∈ nbr x ↔ x ∈ nbr y

namespace RegularGraph
variable {V : Type*} (G : RegularGraph V)

open scoped Classical in
def transition (x y : V) : ℝ := if y ∈ G.nbr x then 1 / (G.deg : ℝ) else 0

lemma row (x : V) (f : V → ℝ) :
    HasSum (fun y => G.transition x y * f y)
      ((∑ y ∈ G.nbr x, f y) / (G.deg : ℝ)) := by
  classical
  have he : ∀ y ∉ G.nbr x, G.transition x y * f y = 0 :=
    fun y hy => by rw [transition, if_neg hy, zero_mul]
  have h : HasSum (fun y => G.transition x y * f y) (∑ y ∈ G.nbr x, G.transition x y * f y) :=
    hasSum_sum_of_ne_finset_zero he
  convert h using 1
  symm
  rw [div_eq_inv_mul, mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [transition, if_pos hy, one_div]

lemma stochastic (x : V) : HasSum (G.transition x) 1 := by
  have hd : (G.deg : ℝ) ≠ 0 := by exact_mod_cast G.positive.ne'
  simpa only [mul_one, sum_const, nsmul_eq_mul, G.regular, div_self hd] using
    G.row x (fun _ => 1)

def walk : Kernel V where
  q := G.transition
  B := 1
  nonneg x y := by
    rw [transition]
    split <;> positivity
  symm x y := by
    classical
    simp only [transition, G.undirected x y]
  rows x := (G.stochastic x).summable
  bound x := (G.stochastic x).tsum_eq.le
  B_nonneg := zero_le_one

open scoped Classical in
/-- Ordinary transition probabilities computed by neighbor averaging. -/
def prob : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | n+1, x, y => (∑ z ∈ G.nbr x, prob n z y) / (G.deg : ℝ)

lemma prob_eq (n : ℕ) (x y : V) : G.prob n x y = G.walk.power n x y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [prob, Kernel.power, ← (G.row x (fun z => G.prob n z y)).tsum_eq]
    exact tsum_congr fun z => congrArg (G.transition x z * ·) (ih z)

def rho : ℝ := ‖G.walk.op‖

/-- The estimate for simple random walk, with graph transitivity
expressed as permutations preserving the neighbor relation. -/
theorem return_bound (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hrho : G.rho < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      G.prob n o o ≤ C * G.rho^n / ((n : ℝ) * √n) := by
  classical
  simp only [prob_eq, rho]
  refine G.walk.return_bound (fun x => (G.stochastic x).tsum_eq) o ?_ hrho
  intro x
  obtain ⟨g,hg,he⟩ := htr x
  refine ⟨g,hg,fun y z => ?_⟩
  change G.transition (g y) (g z) = G.transition y z
  simp only [transition, he]

end RegularGraph
end Counting
end RandomWalks
