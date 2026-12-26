import RandomWalks.SpectralReturn

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting

/-! Real square-summable functions on any set with counting measure.
We give the space its norm from the series defining the inner product.
-/

def space (V : Type*) : Submodule ℝ (V → ℝ) where
  carrier := {f | Summable (fun i => f i ^ 2)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Summable (fun i => x i ^ 2) at hx
    change Summable (fun i => y i ^ 2) at hy
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((hx.add hy).mul_left 2)
    intro i
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (x i - y i)]
  smul_mem' := by
    intro a x hx
    change Summable (fun i => x i ^ 2) at hx
    change Summable (fun i => (a*x i) ^ 2)
    simpa only [mul_pow] using hx.mul_left (a^2)

def L2 (V : Type*) := ↥(space V)

namespace L2
variable {V : Type*}

instance (V : Type*) : AddCommGroup (L2 V) := inferInstanceAs (AddCommGroup ↥(space V))
instance (V : Type*) : Module ℝ (L2 V) := inferInstanceAs (Module ℝ ↥(space V))

def val (f : L2 V) : V → ℝ := (show ↥(space V) from f).val

def ofFun (f : V → ℝ) (hf : Summable (fun i => f i ^ 2)) : L2 V := ⟨f,hf⟩

@[simp] lemma ofFun_val (f : V → ℝ) (hf : Summable (fun i => f i ^ 2)) :
    val (ofFun f hf) = f := rfl

@[simp] lemma zero_apply (i : V) : val 0 i = 0 := rfl
@[simp] lemma add_apply (f g : L2 V) (i : V) : val (f+g) i = val f i + val g i := rfl
@[simp] lemma smul_apply (a : ℝ) (f : L2 V) (i : V) : val (a • f) i = a * val f i := rfl
@[ext] lemma ext {f g : L2 V} (h : ∀ i, val f i = val g i) : f = g := Subtype.ext (funext h)

lemma summable_sq (f : L2 V) : Summable (fun i => val f i ^ 2) :=
  (show ↥(space V) from f).property

lemma summable_pair (f g : L2 V) : Summable (fun i => val f i * val g i) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    _ ((summable_sq f).add (summable_sq g))
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (val f i + val g i), sq_nonneg (val f i), sq_nonneg (val g i)]
  · nlinarith only [sq_nonneg (val f i - val g i), sq_nonneg (val f i), sq_nonneg (val g i)]

@[reducible] private def core (V : Type*) : InnerProductSpace.Core ℝ (L2 V) where
  inner f g := ∑' i, val f i * val g i
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    exact tsum_congr fun i => mul_comm _ _
  re_inner_nonneg f := tsum_nonneg (fun _ => mul_self_nonneg _)
  add_left f g h := by
    simp only [add_apply, add_mul]
    exact (summable_pair f h).tsum_add (summable_pair g h)
  smul_left f g t := by
    simp only [starRingEnd_apply, star_trivial, smul_apply, mul_assoc, tsum_mul_left]
  definite f h := by
    apply ext
    intro i
    have hi : val f i * val f i ≤ 0 := by
      refine le_trans ?_ (le_of_eq h)
      simpa only [sum_singleton] using (summable_pair f f).sum_le_tsum {i}
        (fun _ _ => mul_self_nonneg _)
    rw [zero_apply]
    nlinarith

instance (V : Type*) : NormedAddCommGroup (L2 V) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (L2 V) _ _ _ (core V)
instance (V : Type*) : InnerProductSpace ℝ (L2 V) :=
  InnerProductSpace.ofCore (core V).toCore

lemma inner_eq (f g : L2 V) : ⟪f,g⟫ = ∑' i, val f i * val g i := rfl

lemma norm_sq (f : L2 V) : ‖f‖^2 = ∑' i, val f i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp only [sq]

open scoped Classical in
def delta (i : V) : L2 V :=
  ofFun (fun j => if j = i then 1 else 0) (by
    simpa only [ite_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hasSum_ite_eq i (1 : ℝ)).summable)

lemma inner_delta (f : L2 V) (i : V) : ⟪delta i,f⟫ = val f i := by
  classical
  simp only [inner_eq, delta, ofFun_val, ite_mul, one_mul, zero_mul, tsum_ite_eq]

theorem orthonormal (V : Type*) : Orthonormal ℝ (delta (V := V)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_delta]
  rfl

/-- The coordinate unit vectors give the full Fourier expansion. -/
theorem expansion (f : L2 V) : HasSum (fun z => ⟪delta z, f⟫ • delta z) f := by
  let S : Finset V → L2 V := fun T => ∑ i ∈ T, val f i • delta i
  have hd (T : Finset V) : ‖S T - f‖ ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ T, val f i ^ 2 := by
    have h : ⟪S T, f⟫ = ∑ i ∈ T, val f i ^ 2 := by
      simp only [S, sum_inner, real_inner_smul_left, inner_delta, sq]
    rw [norm_sub_sq_real, h, HilbertKernel.finite_norm (orthonormal V)]
    ring
  have hs : Tendsto (fun T : Finset V => ∑ i ∈ T, val f i ^ 2) atTop (𝓝 (‖f‖^2)) := by
    rw [norm_sq]
    exact (summable_sq f).hasSum
  simp only [inner_delta]
  change Tendsto S atTop (𝓝 f)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.eventually_const_lt (sub_lt_self _ (pow_pos hε 2))] with T hT
  rw [dist_eq_norm]
  have ht := hd T
  nlinarith only [hT, ht, hε, norm_nonneg (S T - f)]

end L2
end Counting
end RandomWalks
