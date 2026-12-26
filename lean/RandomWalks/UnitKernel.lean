import RandomWalks.UnitPower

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
    (hrho : ‖K.op‖ = 1)

def finiteRows : Prop := ∀ x, ∃ T : Finset V, ∀ y ∉ T, K.q x y = 0

include hr in
lemma stochastic_norm : ‖K.op‖ ≤ 1 := by
  let L : Kernel V := {K with B := 1, bound := fun x => (hr x).le, B_nonneg := zero_le_one}
  have eq : K.op = L.op := by
    ext f x
    rw [K.op_apply,L.op_apply]
  rw [eq]
  exact L.norm_le

lemma square_row_finite (hf : K.finiteRows) :
    ∃ T : Finset V, ∀ y ∉ T, HilbertKernel.entry delta (HilbertKernel.square K.op) o y = 0 := by
  classical
  choose S hS using hf
  refine ⟨(S o).biUnion S,?_⟩
  intro y hy
  have h (z : V) : K.q o z * K.q z y = 0 := by
    by_cases hz : z ∈ S o
    · have he : y ∉ S z := fun hu => hy (mem_biUnion.mpr ⟨z,hz,hu⟩)
      rw [hS _ _ he,mul_zero]
    · rw [hS _ _ hz,zero_mul]
  rw [HilbertKernel.square_entry,sq K.op,← (HilbertKernel.compose expansion K.op K.op o y).tsum_eq]
  simp only [K.entry_eq,h,tsum_zero,mul_zero]

lemma uniform_rows {Q : L2 V →L[ℝ] L2 V} {o : V}
    (hn : ∀ x y, 0 ≤ HilbertKernel.entry delta Q x y)
    (ht : HilbertKernel.Transitive delta Q o)
    (hu : HasSum (HilbertKernel.entry delta Q o) 1)
    (hf : ∃ T : Finset V, ∀ y ∉ T, HilbertKernel.entry delta Q o y = 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ x, ∃ T : Finset V,
      (∀ y ∈ T, s ≤ HilbertKernel.entry delta Q x y) ∧
      ∑ y ∈ T, HilbertKernel.entry delta Q x y = 1 := by
  classical
  obtain ⟨T,hT⟩ := hf
  let S := T.filter fun y => 0 < HilbertKernel.entry delta Q o y
  have hs : ∑ y ∈ S, HilbertKernel.entry delta Q o y = 1 := by
    rw [←hu.tsum_eq]
    symm
    apply tsum_eq_sum
    intro y hy
    by_cases h : y ∈ T
    · exact le_antisymm (not_lt.mp (fun he => hy (mem_filter.mpr ⟨h,he⟩))) (hn _ _)
    · exact hT _ h
  have hp : S.Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨z,hz,hm⟩ := exists_min_image S (HilbertKernel.entry delta Q o) hp
  refine ⟨_,(mem_filter.mp hz).2,?_⟩
  intro x
  obtain ⟨g,rfl,hg⟩ := ht x
  refine ⟨S.image g,?_,?_⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [hg]
    exact hm w hw
  · rw [sum_image g.injective.injOn]
    simp only [hg,hs]

include hr htr hrho

theorem unit_tilt_bound (hf : K.finiteRows) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 1 ≤ n → K.power (2*n) o o ≤ C / (n:ℝ)^90) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      Tilt.c (K.evenNormalized o) n ≤ D / ((n:ℝ)*quarter n) := by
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
  rw [hrho,one_pow,inv_one] at row
  obtain ⟨s,hsp,hrow⟩ := uniform_rows pos tr (row o) (K.square_row_finite o hf)
  have hm := K.normalized_moments o hr htr
  have hd := K.even_slope o hr htr
  have eq : K.evenNormalized o = HilbertKernel.moment (HilbertKernel.square K.op) (delta o) := by
    funext i
    rw [evenNormalized,power_eq]
    exact (HilbertKernel.square_power i o o).symm
  rw [eq] at hm hd ⊢
  apply Interval.unit_power (HilbertKernel.square_symm K.symmetric)
    (HilbertKernel.square_positive K.symmetric) (HilbertKernel.square_norm K.symmetric h0)
    pos tr row hm hd hsp hrow hC
  intro n hn'
  rw [←eq,evenNormalized,hrho,one_pow,div_one]
  exact ha n hn'

theorem unit_midpoint (hf : K.finiteRows) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 1 ≤ n → K.power (2*n) o o ≤ C / (n:ℝ)^90) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      K.power (2*n) o o ^ 2 / K.power (4*n) o o ≤ D / ((n:ℝ)*quarter n) := by
  obtain ⟨D,hD,h⟩ := K.unit_tilt_bound o hr htr hrho hf hC ha
  refine ⟨D,hD,fun n hn => ?_⟩
  rw [K.normalized_midpoint o hr n]
  exact (Tilt.midpoint (K.normalized_moments o hr htr) n).2.trans (h n hn)

end Kernel
end Counting
end RandomWalks
