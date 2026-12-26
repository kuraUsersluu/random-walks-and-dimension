import RandomWalks.FieldRanks

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable (R : Type*) [Field R] {T E : Type*} [Fintype T] [AddCommGroup E] [Module R E]
    (v : T → E)

/-- Binary switches, or more generally independent symbols from R,
are sent to their linear combination with the prescribed vectors. -/
def encode : (T → R) →ₗ[R] E where
  toFun x := ∑ t, x t • v t
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul]

lemma encode_range : (encode R v).range = Submodule.span R (Set.range v) := by
  apply le_antisymm
  · intro w hw
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hw
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine LinearMap.mem_range.mpr ⟨fun y => if t=y then 1 else 0,?_⟩
    change ∑ y, (if t=y then (1:R) else 0) • v y = v t
    simp [ite_smul]

lemma rank_add_nullity :
    rank R v + finrank R (encode R v).ker = Fintype.card T := by
  rw [rank,←encode_range,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

lemma rank_le : rank R v ≤ Fintype.card T :=
  (Nat.le_add_right _ _).trans_eq (rank_add_nullity R v)

variable {R}

lemma fiber {D : Type*} [AddCommGroup D] [Module R D] (L : D →ₗ[R] E)
    (x : D) : Nat.card {y : D // L y = L x} = Nat.card L.ker := by
  let e : {y : D // L y = L x} ≃ L.ker :=
    { toFun := fun y => ⟨y.1-x,LinearMap.mem_ker.mpr (by rw [map_sub,y.2,sub_self])⟩
      invFun := fun z => ⟨z.1+x,by rw [map_add,LinearMap.mem_ker.mp z.2,zero_add]⟩
      left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _) }
  exact Nat.card_congr e

/-- Uniform sampling from a nonempty finite type. -/
def uniform (A : Type*) [Fintype A] [Nonempty A] : Law A where
  supp := univ
  w _ := 1/(Fintype.card A:ℝ)
  pos := by intro a _; positivity
  off := by simp
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self]
    positivity

lemma uniform_image {A B : Type*} [Fintype A] [Nonempty A] (f : A → B) (z : B) :
    ((uniform A).image f).w z =
      (Nat.card {x : A // f x = z} : ℝ) / Fintype.card A := by
  rw [Law.image_apply]
  simp only [uniform,←sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
    Fintype.card_subtype,mul_one_div]

end RandomWalks.Fields
