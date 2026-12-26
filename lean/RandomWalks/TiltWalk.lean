import RandomWalks.TiltBridge

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Kernel
open L2

variable {V : Type*} (K : Kernel V) (o : V)
    (hr : ∀ x, ∑' y, K.q x y = 1)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)

/-- The convergence test with tilt a_n/a_{n+1} and summation through
n+1. The even coefficients are normalized by the operator norm. -/
def tiltTest : Prop :=
  Tendsto (Tilt.finiteSum (K.evenNormalized o)) atTop (𝓝 (∑' i, K.evenNormalized o i))

include hr htr

theorem even_slope : Tendsto (Tilt.d (K.evenNormalized o)) atTop (𝓝 0) := by
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have ht : HilbertKernel.Transitive delta K.op o := by
    simpa only [HilbertKernel.Transitive, K.entry_eq] using htr
  have t := (HilbertKernel.normalized_even (orthonormal V) expansion K.symmetric ht
    (HilbertKernel.norm_pos hu o)).2.1
  unfold evenNormalized
  simpa only [power_eq] using t

theorem tilt_formula (n : ℕ) :
    Tilt.finiteSum (K.evenNormalized o) n =
      ∑ i ∈ range (n+2), K.evenNormalized o i *
        (K.evenNormalized o n / K.evenNormalized o (n+1))^i := by
  have ha := K.normalized_moments o hr htr
  unfold Tilt.finiteSum cumul Tilt.b Tilt.d
  simp only [exp_nat_mul,exp_log (div_pos (ha.pos n) (ha.pos (n+1)))]

theorem even_summable (hs : Summable (fun n => K.power n o o)) :
    Summable (K.evenNormalized o) :=
  (K.first_limsup hr o htr hs).1.comp_injective
    (show Function.Injective (fun i : ℕ => 2*i) from fun i j hij => by dsimp at hij; omega)

theorem small_middle_iff_tilt (hs : Summable (fun n => K.power n o o)) :
    SmallMiddle (fun n => K.power n o o) ↔ K.tiltTest o := by
  let p := reweight ‖K.op‖⁻¹ (fun n => K.power n o o)
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have h0 := HilbertKernel.norm_pos hu o
  have hz := inv_pos.mpr h0
  have hp : ∀ n, 0 ≤ p n := ((K.renewal o).reweighted hz.le).p_nonneg
  have eq : K.evenNormalized o = fun i => p (2*i) := by
    funext i
    simp only [p,evenNormalized,reweight,inv_pow,div_eq_mul_inv]
  have ha := K.normalized_moments o hr htr
  unfold tiltTest
  rw [← middle_weight hz, Tilt.limit_iff_small ha (K.even_slope o hr htr)
    (K.even_summable o hr htr hs),eq]
  rw [eq] at ha
  refine ⟨Tilt.small_of_middle hp ha, fun ht => Tilt.middle_of_small hp ha ?_ ?_ ht⟩
  · intro n
    obtain ⟨j,hj⟩ := Nat.even_or_odd' n
    rcases hj with rfl | rfl
    · rw [show 2*j/2 = j by omega]
    · rw [show (2*j+1)/2 = j by omega]
      unfold reweight
      rw [pow_succ, ←mul_assoc, ←div_eq_mul_inv, div_le_iff₀ h0]
      have t := HilbertKernel.odd_bound (e := delta) K.symmetric o j
      rw [← K.power_eq,← K.power_eq] at t
      linarith only [mul_le_mul_of_nonneg_right t (pow_pos hz (2*j)).le]
  · by_cases h : ∃ k, 0 < p (2*k+1)
    · obtain ⟨k,hk⟩ := h
      refine ⟨max 1 (p (2*k+1))⁻¹, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
      filter_upwards [eventually_ge_atTop (2*k+1)] with n hn pn
      obtain ⟨j,hj⟩ := Nat.even_or_odd' n
      rcases hj with rfl | rfl
      · rw [show 2*j/2 = j by omega]
        exact le_mul_of_one_le_left pn.le (le_max_left _ _)
      · rw [show (2*j+1)/2 = j by omega]
        have t := HilbertKernel.concat_loops (orthonormal V) expansion
          (P := K.op) (fun x y => by rw [K.entry_eq]; exact K.nonneg x y) o (2*k+1) (2*(j-k))
        have v := mul_le_mul_of_nonneg_right t (pow_pos hz (2*k+1+2*(j-k))).le
        have u : p (2*k+1) * p (2*(j-k)) ≤ p (2*k+1+2*(j-k)) := by
          unfold p reweight
          rw [mul_mul_mul_comm, ←pow_add]
          simpa only [power_eq,HilbertKernel.moment,HilbertKernel.entry] using v
        rw [show 2*k+1+2*(j-k) = 2*j+1 by omega] at u
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) pn.le)
        rw [le_inv_mul_iff₀ hk]
        exact (mul_le_mul_of_nonneg_left (ha.mono (Nat.sub_le j k)) hk.le).trans u
    · push Not at h
      refine ⟨1,zero_lt_one,Eventually.of_forall fun n hn => ?_⟩
      obtain ⟨j,hj⟩ := Nat.even_or_odd' n
      rcases hj with rfl | rfl
      · rw [show 2*j/2 = j by omega,one_mul]
      · exact False.elim (hn.not_ge (h j))

theorem limit_iff_tilt (hs : Summable (fun n => K.power n o o)) :
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) ↔ K.tiltTest o :=
  ((K.full_criterion hr o htr).1 hs).trans (K.small_middle_iff_tilt o hr htr hs)

end Kernel
namespace RegularGraph
variable {V : Type*} (G : RegularGraph V)

theorem limit_iff_tilt (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hs : Summable (fun n => G.prob n o o)) :
    let a := fun i => G.prob (2*i) o o / G.rho^(2*i)
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) ↔
    Tendsto (fun n => ∑ i ∈ range (n+2), a i * (a n/a (n+1))^i)
      atTop (𝓝 (∑' i, a i)) := by
  have hr := fun x => (G.stochastic x).tsum_eq
  have ht := G.walk_transitive o htr
  simp only [prob_eq,first_eq,rho] at hs ⊢
  have h := G.walk.limit_iff_tilt o hr ht hs
  unfold Kernel.tiltTest at h
  rw [show Tilt.finiteSum (G.walk.evenNormalized o) = _ from
    funext (G.walk.tilt_formula o hr ht)] at h
  exact h

end RegularGraph
end Counting
end RandomWalks
