import RandomWalks.DimensionSpectral

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Kernel
open L2 Dimension

variable {V : Type*} (K : Kernel V) (o : V) (h1 : ‖K.op‖ ≤ 1)

lemma even_norm (n : ℕ) : K.power (2*n) o o = ‖(K.op^n) (delta o)‖^2 := by
  rw [power_eq,HilbertKernel.entry,←real_inner_self_eq_norm_sq,
    (HilbertKernel.symm_pow K.symmetric n).apply_clm,
    ←ContinuousLinearMap.mul_apply,←pow_add,two_mul]

include h1

theorem even_antitone : Antitone (evenPart (fun n => K.power n o o)) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [evenPart,K.even_norm,pow_succ' K.op,ContinuousLinearMap.mul_apply]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (K.op.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

lemma odd_even (n : ℕ) : K.power (2*n+1) o o ≤ K.power (2*n) o o := by
  have t := HilbertKernel.odd_bound (e := delta) K.symmetric o n
  rw [←K.power_eq,←K.power_eq] at t
  exact t.trans (mul_le_of_le_one_left ((K.renewal o).p_nonneg _) h1)

lemma prob_le_one (n : ℕ) : K.power n o o ≤ 1 := by
  have t (i : ℕ) : K.power (2*i) o o ≤ 1 :=
    (K.even_antitone o h1 (Nat.zero_le i)).trans_eq (K.renewal o).initial
  obtain ⟨i,hi⟩ := Nat.even_or_odd' n
  rcases hi with rfl | rfl
  · exact t i
  · exact (K.odd_even o h1 i).trans (t i)

theorem return_dyadic :
    (∑' i, K.first o i) = 1 ↔ ¬ Summable (fun j : ℕ => (2:ℝ)^j * K.power (2*2^j) o o) := by
  simpa only [dyadic,evenPart] using Dimension.return_dyadic (K.renewal o) (K.prob_le_one o h1)
      (K.odd_even o h1) (K.even_antitone o h1)

theorem spectral_return {d : ℝ} (hd : Spectral (fun n => K.power n o o) d)
    (hne : d ≠ 2) : (∑' i, K.first o i) = 1 ↔ d < 2 :=
  noncritical (K.renewal o) (K.prob_le_one o h1) (K.odd_even o h1) hd hne

theorem logarithmic_return {b : ℝ} (hc : LogProfile (fun i => K.power (2*i) o o) b) :
    Spectral (fun n => K.power n o o) 2 ∧ ((∑' i, K.first o i) = 1 ↔ b ≤ 1) :=
  critical_return (K.renewal o) (K.prob_le_one o h1)
    (K.odd_even o h1) (K.even_antitone o h1) hc

end Kernel

namespace RegularGraph
open Dimension

variable {V : Type*} (G : RegularGraph V) (o : V)

theorem return_dyadic :
    (∑' i, G.first o i) = 1 ↔ ¬ Summable (fun j : ℕ => (2:ℝ)^j * G.prob (2*2^j) o o) := by
  simp only [first_eq,prob_eq]
  exact G.walk.return_dyadic o G.walk.norm_le

theorem spectral_return {d : ℝ} (hd : Spectral (fun n => G.prob n o o) d)
    (hne : d ≠ 2) : (∑' i, G.first o i) = 1 ↔ d < 2 := by
  simp only [first_eq,prob_eq] at hd ⊢
  exact G.walk.spectral_return o G.walk.norm_le hd hne

theorem logarithmic_return {b : ℝ} (hc : LogProfile (fun i => G.prob (2*i) o o) b) :
    Spectral (fun n => G.prob n o o) 2 ∧ ((∑' i, G.first o i) = 1 ↔ b ≤ 1) := by
  simp only [first_eq,prob_eq] at hc ⊢
  exact G.walk.logarithmic_return o G.walk.norm_le hc

end RegularGraph
end Counting
end RandomWalks
