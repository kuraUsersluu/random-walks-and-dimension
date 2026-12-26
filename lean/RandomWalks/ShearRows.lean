import RandomWalks.ShearProbability

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {R ι κ : Type*} [Field R] [Algebra R F] [Fintype ι] [Fintype κ]

/-- A right inverse of the matrix with rows m, computed in the base field. -/
lemma inverse_rows {m : ι → κ → R} (hm : LinearIndependent R m) :
    ∃ r : κ → ι → R, ∀ i j, ∑ k, m i k * r k j = if i = j then 1 else 0 := by
  have hh : (Fields.encode R m).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact funext (Fintype.linearIndependent_iff.mp hm x hx)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hh
  refine ⟨fun k => L (Pi.single k 1),?_⟩
  intro i j
  have he : ∑ k, m i k • (Pi.single k (1:R) : κ → R) = m i := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  have hs : Fields.encode R m (Pi.single i 1) = m i := by
    change ∑ s, (Pi.single i (1:R) : ι → R) s • m s = m i
    simp [Pi.single_apply,ite_smul]
  have hr : L (m i) = Pi.single i 1 := by
    rw [←hs]
    exact DFunLike.congr_fun hL _
  have hd := congrArg (fun t : κ → R => L t j) he
  simpa only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    hr,Pi.single_apply,eq_comm] using hd

variable (F)
def rowMap (m : ι → κ → R) : (κ → F) →+ (ι → F) where
  toFun x i := ∑ k, algebraMap R F (m i k) * x k
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]

/-- Binary row independence suffices even though the inputs to the
random linear combinations range over the whole extension field. -/
theorem row_onto {m : ι → κ → R} (hm : LinearIndependent R m) :
    Function.Surjective (rowMap F m) := by
  obtain ⟨r,hr⟩ := inverse_rows hm
  intro y
  refine ⟨fun k => ∑ j, algebraMap R F (r k j)*y j,?_⟩
  ext i
  change ∑ k, algebraMap R F (m i k) * (∑ j, algebraMap R F (r k j)*y j) = y i
  simp only [mul_sum,←mul_assoc,←map_mul]
  rw [sum_comm]
  simp only [←sum_mul,←map_sum,hr]
  simp [ite_mul]

end RandomWalks.Shears
