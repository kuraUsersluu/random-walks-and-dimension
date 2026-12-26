import RandomWalks.UnitKernel

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks

/-- Two explicit alternatives for the ordinary return probabilities.
Only the unit-norm branch of the theorem uses these assumptions. -/
def UnitAlternative (p : Seq) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → p (2*n) ≤ C*p (4*n)) ∨
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → p (2*n) ≤ C / (n:ℝ)^90)

lemma summable_ratio {p u : Seq} (hp : ∀ i, 0 ≤ p i) (hu : Summable u)
    (h : ∀ n, 1 ≤ n → p (2*n)^2 / p (4*n) ≤ u n) :
    Summable (fun n => p (2*n)^2 / p (4*n)) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun i => div_nonneg (sq_nonneg _) (hp _))
    (fun i => h _ (Nat.succ_pos i)) ((summable_nat_add_iff 1).mpr hu)

lemma doubling_midpoint {p : Seq} (hp : ∀ i, 0 ≤ p i) (hs : Summable p) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n : ℕ, 1 ≤ n → p (2*n) ≤ C*p (4*n)) :
    Summable (fun n => p (2*n)^2 / p (4*n)) := by
  have he : Summable (fun n => p (2*n)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => 2*n) from
      fun i j e => by dsimp at e; omega)
  apply summable_ratio hp (he.mul_left C)
  intro n hn
  rcases (hp (4*n)).eq_or_lt with hz | hz
  · rw [←hz,div_zero]
    exact mul_nonneg hC (hp _)
  · rw [div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right (h n hn) (hp (2*n))]

namespace Counting
namespace Kernel
open L2

variable {V : Type*} (K : Kernel V) (o : V)
    (hr : ∀ x, ∑' y, K.q x y = 1)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)

include hr htr

theorem unit_limit (hrho : ‖K.op‖ = 1) (hf : K.finiteRows)
    (hs : Summable (fun n => K.power n o o))
    (ha : UnitAlternative (fun n => K.power n o o)) :
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o)^2)) := by
  have hp : ∀ n, 0 ≤ K.power n o o := (K.renewal o).p_nonneg
  have h : Summable (fun n => K.power (2*n) o o ^ 2 / K.power (4*n) o o) := by
    rcases ha with ⟨C,hC,hd⟩ | ⟨C,hC,hu⟩
    · exact doubling_midpoint (p := fun n => K.power n o o) hp hs hC hd
    · obtain ⟨D,_,hD⟩ := K.unit_midpoint o hr htr hrho hf hC hu
      apply summable_ratio (p := fun n => K.power n o o) hp (summable_quarterProfile.mul_left D)
      intro n hn
      simpa only [quarterProfile,mul_one_div] using hD n hn
  simpa only [hrho,one_pow,div_one] using (K.limit_of_midpoint hr o htr h).2.2

/-- The unit-norm assumptions occur under an implication, so no
restriction on support or return decay is used below norm one. -/
theorem return_limit (hs : Summable (fun n => K.power n o o))
    (ha : ‖K.op‖ = 1 → K.finiteRows ∧ UnitAlternative (fun n => K.power n o o)) :
    Summable (fun n => K.power n o o / ‖K.op‖^n) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  rcases (K.stochastic_norm hr).lt_or_eq with h | h
  · exact K.subunit_limit o hr htr h
  · simp only [h,one_pow,div_one]
    exact ⟨hs,K.unit_limit o hr htr h (ha h).1 hs (ha h).2⟩

end Kernel
namespace RegularGraph

variable {V : Type*} (G : RegularGraph V) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)

theorem finiteRows : G.walk.finiteRows := by
  classical
  intro x
  refine ⟨G.nbr x,?_⟩
  intro y hy
  change G.transition x y = 0
  rw [transition,if_neg hy]

include htr

theorem unit_midpoint (hrho : G.rho = 1) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 1 ≤ n → G.prob (2*n) o o ≤ C / (n:ℝ)^90) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      G.prob (2*n) o o ^ 2 / G.prob (4*n) o o ≤ D / ((n:ℝ)*quarter n) := by
  simp only [prob_eq] at ha ⊢
  exact G.walk.unit_midpoint o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hrho G.finiteRows hC ha

theorem unit_limit (hrho : G.rho = 1) (hs : Summable (fun n => G.prob n o o))
    (ha : UnitAlternative (fun n => G.prob n o o)) :
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o)^2)) := by
  simp only [prob_eq,first_eq] at ha hs ⊢
  exact G.walk.unit_limit o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hrho G.finiteRows hs ha

theorem return_limit (hs : Summable (fun n => G.prob n o o))
    (ha : G.rho = 1 → UnitAlternative (fun n => G.prob n o o)) :
    Summable (fun n => G.prob n o o / G.rho^n) ∧
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) := by
  simp only [prob_eq,first_eq,rho] at ha hs ⊢
  exact G.walk.return_limit o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hs (fun h => ⟨G.finiteRows,ha h⟩)

end RegularGraph
end Counting
end RandomWalks
