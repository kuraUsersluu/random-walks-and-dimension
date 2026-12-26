import RandomWalks.FirstLimit
import RandomWalks.RegularGraph

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

/-! Finiteness at the convergence parameter for a transient symmetric
transitive walk. In the case of norm less than one we use the finite
Green sum for the normalized square proved by the power estimate. -/

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E} {o : V}

theorem critical_summable (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ entry e P x y)
    (hr : ∀ x, HasSum (entry e P x) 1) (ht : Transitive e P o)
    (hs : Summable (moment P (e o))) :
    Summable (reweight ‖P‖⁻¹ (moment P (e o))) := by
  have h0 := norm_pos hr o
  have hp (n : ℕ) : 0 ≤ moment P (e o) n := nonneg_pow he hb hn n o o
  have hq (n : ℕ) : 0 ≤ reweight ‖P‖⁻¹ (moment P (e o)) n :=
    mul_nonneg (hp n) (pow_pos (inv_pos.mpr h0) _).le
  rcases lt_or_ge ‖P‖ 1 with hlt | hge
  · have pos (x y : V) : 0 ≤ entry e (square P) x y := by
      rw [square_entry]
      exact mul_nonneg (by positivity) (nonneg_pow he hb hn _ _ _)
    have tr : Transitive e (square P) o := by
      intro x
      obtain ⟨g,hg,hu⟩ := ht x
      exact ⟨g,hg,fun y z => by rw [square_entry,square_entry,preserve_pow he hb g hu]⟩
    have row (x : V) : HasSum (entry e (square P) x) ((‖P‖^2)⁻¹) := by
      have h := (stochastic_square hb hn hr x).mul_left (‖P‖^2)⁻¹
      rw [mul_one] at h
      rw [show entry e (square P) x = fun y => (‖P‖^2)⁻¹ * entry e (P^2) x y from
        funext fun _ => square_entry _ _]
      exact h
    have hB : 1 < (‖P‖^2)⁻¹ := by
      rw [one_lt_inv₀ (by positivity)]
      nlinarith
    have h := (transitive_decay he hb (square_symm hP) (square_positive hP)
      (square_norm hP h0) pos o tr row hB).1
    have hE : Summable (fun n => reweight ‖P‖⁻¹ (moment P (e o)) (2*n)) := by
      simp only [square_power] at h
      simpa only [reweight, moment, entry, inv_pow, div_eq_mul_inv] using h
    refine hE.even_add_odd (Summable.of_nonneg_of_le (fun i => hq _) ?_ hE)
    intro i
    unfold reweight
    rw [pow_succ, ← mul_assoc]
    have t : moment P (e o) (2*i+1) ≤ ‖P‖ * moment P (e o) (2*i) := odd_bound hP o i
    have a := mul_le_mul_of_nonneg_right t (pow_pos (inv_pos.mpr h0) (2*i)).le
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith only [a]
  · refine Summable.of_nonneg_of_le hq (fun i => ?_) hs
    exact mul_le_of_le_one_right (hp i)
      (pow_le_one₀ (inv_pos.mpr h0).le (inv_le_one_of_one_le₀ hge))

end HilbertKernel

namespace Counting
namespace Kernel
open L2

variable {V : Type*} (K : Kernel V)

open scoped Classical in
/-- Paths from o to x with no visit to o at positive times. -/
def avoid (o : V) : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | n+1, x => if x = o then 0 else ∑' y, K.q x y * avoid o n y

/-- The last step back to o follows a path avoiding o. -/
def first (o : V) : Seq
  | 0 => 0
  | n+1 => ∑' y, K.q o y * K.avoid o n y

theorem avoid_eq (o : V) (n : ℕ) (x : V) :
    K.avoid o n x = ⟪delta x,Killed.avoid K.op (delta o) n⟫ := by
  classical
  induction n generalizing x with
  | zero => rw [avoid, Killed.avoid_zero, orthonormal_iff_ite.mp (orthonormal V)]
  | succ n ih =>
    rw [avoid, ← (Killed.avoid_series (orthonormal V) expansion K.op o x n).tsum_eq]
    by_cases hx : x = o
    · simp [hx]
    · simp [hx,ih,entry_eq]

theorem first_eq (o : V) : K.first o = Killed.first K.op (delta o) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [first, ← (Killed.first_series expansion K.op o n).tsum_eq]
    simp only [avoid_eq, entry_eq]

theorem moment_eq (o : V) :
    (fun n => K.power n o o) = HilbertKernel.moment K.op (delta o) :=
  funext fun n => K.power_eq n o o

theorem renewal (o : V) : Renewal (fun n => K.power n o o) (K.first o) := by
  rw [moment_eq,first_eq]
  exact Killed.renewal (orthonormal V) expansion
    (fun x y => by rw [K.entry_eq]; exact K.nonneg x y) o

/-- A transient symmetric transitive Markov kernel has a finite
critical Green sum and the stated upper limit on admissible lengths. -/
theorem first_limsup (hr : ∀ x, ∑' y, K.q x y = 1) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)
    (hs : Summable (fun n => K.power n o o)) :
    Summable (fun n => K.power n o o / ‖K.op‖^n) ∧
    limsup (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o}) =
      (1 / ∑' n, K.power n o o / ‖K.op‖^n)^2 := by
  have hn (x y : V) : 0 ≤ HilbertKernel.entry delta K.op x y := by
    rw [K.entry_eq]
    exact K.nonneg x y
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have ht : HilbertKernel.Transitive delta K.op o := by
    simpa only [HilbertKernel.Transitive, K.entry_eq] using htr
  rw [K.moment_eq] at hs
  have h := HilbertKernel.critical_summable (orthonormal V) expansion K.symmetric hn hu ht hs
  have t := Killed.critical_limsup (orthonormal V) expansion K.symmetric hn ht
    (HilbertKernel.norm_pos hu o) h
  rw [K.first_eq]
  unfold reweight at h
  simpa only [power_eq, HilbertKernel.moment, HilbertKernel.entry, reweight,
    inv_pow, div_eq_mul_inv] using And.intro h t

end Kernel

namespace RegularGraph

variable {V : Type*} (G : RegularGraph V)

open scoped Classical in
/-- Neighbor averaging with the initial site deleted after time zero. -/
def avoid (o : V) : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | n+1, x => if x = o then 0 else (∑ y ∈ G.nbr x, avoid o n y) / (G.deg : ℝ)

def first (o : V) : Seq
  | 0 => 0
  | n+1 => (∑ y ∈ G.nbr o, G.avoid o n y) / (G.deg : ℝ)

theorem avoid_eq (o : V) (n : ℕ) (x : V) :
    G.avoid o n x = G.walk.avoid o n x := by
  classical
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [avoid, Kernel.avoid, ← (G.row x (fun y => G.avoid o n y)).tsum_eq]
    simp only [ih,walk]

theorem first_eq (o : V) : G.first o = G.walk.first o := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [first, Kernel.first, ← (G.row o (fun y => G.avoid o n y)).tsum_eq]
    simp only [avoid_eq,walk]

theorem renewal (o : V) : Renewal (fun n => G.prob n o o) (G.first o) := by
  simp only [prob_eq,first_eq]
  exact G.walk.renewal o

/-- The conclusion uses only the neighbor sets and the norm of the walk.
Periodicity is handled by taking the upper limit on the support. -/
theorem first_limsup (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hs : Summable (fun n => G.prob n o o)) :
    Summable (fun n => G.prob n o o / G.rho^n) ∧
    limsup (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o}) =
      (1 / ∑' n, G.prob n o o / G.rho^n)^2 := by
  classical
  simp only [prob_eq, first_eq, rho] at hs ⊢
  refine G.walk.first_limsup (fun x => (G.stochastic x).tsum_eq) o ?_ hs
  intro x
  obtain ⟨g,hg,he⟩ := htr x
  refine ⟨g,hg,fun y z => ?_⟩
  change G.transition (g y) (g z) = G.transition y z
  simp only [transition,he]

end RegularGraph
end Counting
end RandomWalks
