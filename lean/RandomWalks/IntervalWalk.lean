import RandomWalks.IntervalTransfer

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Kernel
open L2

variable {V : Type*} (K : Kernel V) (o : V)
    (hr : ∀ x, ∑' y, K.q x y = 1)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)
    (hrho : ‖K.op‖ < 1)

include hrho

lemma subunit_summable : Summable (fun n => K.power n o o) := by
  have e : ‖delta o‖ = 1 := (orthonormal V).1 o
  have t (n : ℕ) : ‖(K.op^n) (delta o)‖ ≤ ‖K.op‖^n := by
    induction n with
    | zero => simp [e]
    | succ n ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply]
      exact (K.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  refine Summable.of_nonneg_of_le (K.renewal o).p_nonneg (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg K.op) hrho)
  rw [power_eq,HilbertKernel.entry]
  apply (real_inner_le_norm _ _).trans
  rw [e,one_mul]
  exact t n

include hr htr

/-- Tilted finite sums converge at the convergence parameter.
The columns of the transition matrix may have infinite support. -/
theorem subunit_tilt : K.tiltTest o := by
  have hn (x y : V) : 0 ≤ HilbertKernel.entry delta K.op x y := by
    rw [K.entry_eq]
    exact K.nonneg x y
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have ht : HilbertKernel.Transitive delta K.op o := by
    simpa only [HilbertKernel.Transitive,K.entry_eq] using htr
  have h0 := HilbertKernel.norm_pos hu o
  have pos (x y : V) : 0 ≤ HilbertKernel.entry delta (HilbertKernel.square K.op) x y := by
    rw [HilbertKernel.square_entry]
    exact mul_nonneg (by positivity)
      (HilbertKernel.nonneg_pow (orthonormal V) expansion hn _ _ _)
  have tr : HilbertKernel.Transitive delta (HilbertKernel.square K.op) o := by
    intro x
    obtain ⟨g,hg,hg'⟩ := ht x
    exact ⟨g,hg,fun y z => by rw [HilbertKernel.square_entry,HilbertKernel.square_entry,
      HilbertKernel.preserve_pow (orthonormal V) expansion g hg']⟩
  have row (x : V) : HasSum (HilbertKernel.entry delta (HilbertKernel.square K.op) x)
      ((‖K.op‖^2)⁻¹) := by
    have h := (HilbertKernel.stochastic_square expansion hn hu x).mul_left (‖K.op‖^2)⁻¹
    rw [mul_one] at h
    rw [show HilbertKernel.entry delta (HilbertKernel.square K.op) x =
      fun y => (‖K.op‖^2)⁻¹ * HilbertKernel.entry delta (K.op^2) x y from
        funext fun _ => HilbertKernel.square_entry _ _]
    exact h
  have hB : 1 < (‖K.op‖^2)⁻¹ := by
    rw [one_lt_inv₀ (by positivity)]
    nlinarith
  have ha := K.normalized_moments o hr htr
  have hd := K.even_slope o hr htr
  have hs := K.even_summable o hr htr (K.subunit_summable o hrho)
  have eq : K.evenNormalized o = HilbertKernel.moment (HilbertKernel.square K.op) (delta o) := by
    funext i
    rw [evenNormalized,power_eq]
    exact (HilbertKernel.square_power i o o).symm
  unfold tiltTest
  rw [eq] at ha hd hs ⊢
  exact (Tilt.limit_iff_small ha hd hs).mpr (Tilt.small_of_records ha
    (Tilt.record_small ha hd hs (Interval.record_relative
      (HilbertKernel.square_symm K.symmetric) (HilbertKernel.square_positive K.symmetric)
      (HilbertKernel.square_norm K.symmetric h0) pos tr row hB ha hd)))

/-- The full first-return ratio limit on all admissible times, for
every symmetric transitive stochastic array of operator norm below one. -/
theorem subunit_limit :
    Summable (fun n => K.power n o o / ‖K.op‖^n) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  have hs := K.subunit_summable o hrho
  exact ⟨(K.first_limsup hr o htr hs).1,
    (K.limit_iff_tilt o hr htr hs).mpr (K.subunit_tilt o hr htr hrho)⟩

end Kernel
namespace RegularGraph
variable {V : Type*} (G : RegularGraph V)

theorem subunit_limit (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hrho : G.rho < 1) :
    Summable (fun n => G.prob n o o / G.rho^n) ∧
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) := by
  simp only [prob_eq,first_eq,rho]
  exact G.walk.subunit_limit o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hrho

end RegularGraph
end Counting
end RandomWalks
