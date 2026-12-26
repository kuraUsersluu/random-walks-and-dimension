import RandomWalks.LawImage
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {R F ι : Type*} [Field R] [Field F] [Algebra R F] [Fintype ι]
variable (V : Submodule R F) (U : ι → Submodule R F)

/-- There is one distinguished summand, with coefficient one.
Each of the other summands has its own nonzero coefficient. -/
def combine (a : ι → Fˣ) : (V × ((i : ι) → U i)) →ₗ[R] F where
  toFun u := (u.1 : F) + ∑ i, (a i : F) * (u.2 i : F)
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,mul_add,sum_add_distrib]
    abel
  map_smul' c u := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      mul_smul_comm,smul_add,smul_sum,RingHom.id_apply]

lemma pivot {a : ι → Fˣ} {u : V × ((i : ι) → U i)}
    (hu : u ≠ 0) (hz : combine V U a u = 0) :
    ∃ i, (u.2 i : F) ≠ 0 := by
  by_contra! h
  have hs : u.2 = 0 := funext fun i => Subtype.ext (h i)
  change (u.1 : F) + ∑ i, (a i : F) * (u.2 i : F) = 0 at hz
  simp only [h,mul_zero,sum_const_zero,add_zero] at hz
  exact hu (Prod.ext (Subtype.ext hz) hs)

lemma determine {a b : ι → Fˣ} {u : V × ((i : ι) → U i)} {i : ι}
    (ha : combine V U a u = 0) (hb : combine V U b u = 0)
    (hi : (u.2 i : F) ≠ 0) (he : ∀ j, j ≠ i → a j = b j) : a = b := by
  have ht : ∑ j ∈ univ.erase i, (a j : F) * (u.2 j : F) =
      ∑ j ∈ univ.erase i, (b j : F) * (u.2 j : F) := by
    exact sum_congr rfl fun j hj => by rw [he _ (mem_erase.mp hj).1]
  have hs : ∑ j, (a j : F) * (u.2 j : F) = ∑ j, (b j : F) * (u.2 j : F) :=
    add_left_cancel (show (u.1 : F) + _ = (u.1 : F) + _ from ha.trans hb.symm)
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i),ht] at hs
  have hv : a i = b i := Units.ext (mul_right_cancel₀ hi (add_left_cancel hs))
  exact funext fun j => if h : j = i then by rw [h,hv] else he j h

lemma relation {a : ι → Fˣ} (h : ¬Function.Injective (combine V U a)) :
    ∃ u, u ≠ 0 ∧ combine V U a u = 0 := by
  by_contra! hn
  apply h
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u hu => by
    by_contra he
    exact hn u he hu)

/-- A bad array and a spare scalar can be encoded by an arbitrary
array and a relation. Replacing the pivot entry by the spare scalar
does not lose information, since the relation determines that entry. -/
lemma count [Finite F] :
    Nat.card {a : ι → Fˣ // ¬Function.Injective (combine V U a)} * Nat.card Fˣ ≤
    Nat.card (ι → Fˣ) * Nat.card (V × ((i : ι) → U i)) := by
  let B := {a : ι → Fˣ // ¬Function.Injective (combine V U a)}
  choose v hv hz using fun a : B => relation V U a.property
  let index (u : V × ((i : ι) → U i)) (h : ∃ i, (u.2 i : F) ≠ 0) := h.choose
  have hex (a : B) : ∃ i, ((v a).2 i : F) ≠ 0 := pivot V U (hv a) (hz a)
  let pick (a : B) := index (v a) (hex a)
  let code (p : B × Fˣ) :=
    (Function.update p.1.val (pick p.1) p.2,v p.1)
  have hinj : Function.Injective code := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨hc,he⟩ := Prod.mk.inj h
    change v a = v b at he
    have hi : pick a = pick b := by
      unfold pick index
      congr 1
      rw [he]
    change Function.update a.val (pick a) x = Function.update b.val (pick b) y at hc
    rw [←hi] at hc
    have hxy : x = y := by simpa using congrFun hc (pick a)
    have h₁ := hz b
    rw [←he] at h₁
    have h₂ : ((v a).2 (pick a) : F) ≠ 0 := (hex a).choose_spec
    have hab : a.val = b.val := determine V U (hz a) h₁ h₂ fun j hj => by
      simpa only [Function.update_of_ne hj] using congrFun hc j
    exact Prod.ext (Subtype.ext hab) hxy
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective code hinj

end RandomWalks.Fields
