import RandomWalks.RecordPower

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

include hr htr hrho

/-- A power bound for the minimum of the exponential tilt. -/
theorem subunit_tilt_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      Tilt.c (K.evenNormalized o) n ≤ D / ((n:ℝ)*√n) := by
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
  have eq : K.evenNormalized o = HilbertKernel.moment (HilbertKernel.square K.op) (delta o) := by
    funext i
    rw [evenNormalized,power_eq]
    exact (HilbertKernel.square_power i o o).symm
  rw [eq] at ha hd ⊢
  exact Interval.tilted_power (HilbertKernel.square_symm K.symmetric)
    (HilbertKernel.square_positive K.symmetric) (HilbertKernel.square_norm K.symmetric h0)
    pos tr row hB ha hd

/-- The return at the midpoint of a bridge of length 4n. -/
theorem subunit_midpoint :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      K.power (2*n) o o ^ 2 / K.power (4*n) o o ≤ D / ((n:ℝ)*√n) := by
  obtain ⟨D,hD,h⟩ := K.subunit_tilt_bound o hr htr hrho
  refine ⟨D,hD,fun n hn => ?_⟩
  rw [K.normalized_midpoint o hr n]
  exact (Tilt.midpoint (K.normalized_moments o hr htr) n).2.trans (h n hn)

/-- An estimate away from either endpoint of any even bridge
when the visit also occurs at an even time. -/
theorem subunit_even_visit :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m n : ℕ, 1 ≤ m → 2*m ≤ n →
      K.power (2*m) o o * K.power (2*(n-m)) o o / K.power (2*n) o o ≤
        D / ((m:ℝ)*√m) := by
  obtain ⟨D,hD,h⟩ := K.subunit_tilt_bound o hr htr hrho
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have h0 := HilbertKernel.norm_pos hu o
  have ha := K.normalized_moments o hr htr
  refine ⟨D,hD,fun m n hm hmn => ?_⟩
  have t := (Tilt.bridge_majorant ha hmn).trans ((Tilt.midpoint ha m).2.trans (h m hm))
  apply le_trans _ t
  apply le_of_eq
  unfold evenNormalized
  have e : ‖K.op‖^(2*n) = ‖K.op‖^(2*m)*‖K.op‖^(2*(n-m)) := by
    rw [←pow_add,show 2*m+2*(n-m)=2*n by omega]
  rw [e]
  field_simp

end Kernel
namespace RegularGraph
variable {V : Type*} (G : RegularGraph V)

theorem subunit_midpoint (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hrho : G.rho < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      G.prob (2*n) o o ^ 2 / G.prob (4*n) o o ≤ D / ((n:ℝ)*√n) := by
  simp only [prob_eq]
  exact G.walk.subunit_midpoint o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hrho

end RegularGraph
end Counting
end RandomWalks
