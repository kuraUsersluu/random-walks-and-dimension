import RandomWalks.FullCriterion

open Filter Finset
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Kernel
open L2

variable {V : Type*} (K : Kernel V)

/-- The conditional expectation criterion and the summable midpoint
test directly in the transition array. -/
theorem full_criterion (hr : ∀ x, ∑' y, K.q x y = 1) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z) :
    let p := fun n => K.power n o o
    let lim := Tendsto (fun n => K.first o n / p n)
      (atTop ⊓ principal {n | 0 < p n}) (𝓝 ((1 / ∑' n, p n / ‖K.op‖^n)^2))
    (Summable p → (lim ↔ SmallMiddle p)) ∧
    (Summable (midpoint p) → Summable (fun n => p n / ‖K.op‖^n) ∧ SmallMiddle p ∧ lim) := by
  have hn (x y : V) : 0 ≤ HilbertKernel.entry delta K.op x y := by
    rw [K.entry_eq]
    exact K.nonneg x y
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have ht : HilbertKernel.Transitive delta K.op o := by
    simpa only [HilbertKernel.Transitive, K.entry_eq] using htr
  obtain ⟨u,v⟩ := HilbertKernel.full_criterion (orthonormal V) expansion K.symmetric hn ht
    (HilbertKernel.norm_pos hu o)
  have cs := HilbertKernel.critical_summable (orthonormal V) expansion K.symmetric hn hu ht
  dsimp only
  rw [K.first_eq]
  constructor
  · intro hp
    rw [K.moment_eq] at hp
    have t := u (cs hp)
    rw [← K.moment_eq] at t
    simpa only [reweight,inv_pow,div_eq_mul_inv] using t
  · intro hs
    rw [K.moment_eq] at hs
    have t := v hs
    rw [← K.moment_eq] at t
    unfold reweight at t
    simpa only [inv_pow,div_eq_mul_inv] using t

theorem limit_iff_middle (hr : ∀ x, ∑' y, K.q x y = 1) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)
    (hs : Summable (fun n => K.power n o o)) :
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop ⊓ principal {n | 0 < K.power n o o},
      middleVisits (fun i => K.power i o o) m n ≤ ε :=
  ((K.full_criterion hr o htr).1 hs).trans (middleVisits_iff _)

theorem limit_of_midpoint (hr : ∀ x, ∑' y, K.q x y = 1) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)
    (hs : Summable (fun i => K.power (2*i) o o ^ 2 / K.power (4*i) o o)) :
    Summable (fun n => K.power n o o / ‖K.op‖^n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop ⊓ principal {n | 0 < K.power n o o},
      middleVisits (fun i => K.power i o o) m n ≤ ε) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  obtain ⟨u,v,w⟩ := (K.full_criterion hr o htr).2 hs
  exact ⟨u,(middleVisits_iff _).mp v,w⟩

end Kernel
namespace RegularGraph
variable {V : Type*} (G : RegularGraph V) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)

include htr

lemma walk_transitive :
    ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, G.walk.q (g y) (g z) = G.walk.q y z := by
  classical
  intro x
  obtain ⟨g,hg,he⟩ := htr x
  refine ⟨g,hg,fun y z => ?_⟩
  change G.transition (g y) (g z) = G.transition y z
  simp only [transition,he]

theorem limit_iff_middle (hs : Summable (fun n => G.prob n o o)) :
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop ⊓ principal {n | 0 < G.prob n o o},
      middleVisits (fun i => G.prob i o o) m n ≤ ε := by
  simp only [prob_eq,first_eq,rho] at hs ⊢
  exact G.walk.limit_iff_middle (fun x => (G.stochastic x).tsum_eq) o
    (G.walk_transitive o htr) hs

theorem limit_of_midpoint
    (hs : Summable (fun i => G.prob (2*i) o o ^ 2 / G.prob (4*i) o o)) :
    Summable (fun n => G.prob n o o / G.rho^n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop ⊓ principal {n | 0 < G.prob n o o},
      middleVisits (fun i => G.prob i o o) m n ≤ ε) ∧
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) := by
  simp only [prob_eq, first_eq, rho] at hs ⊢
  exact G.walk.limit_of_midpoint (fun x => (G.stochastic x).tsum_eq) o
    (G.walk_transitive o htr) hs

end RegularGraph
end Counting
end RandomWalks
