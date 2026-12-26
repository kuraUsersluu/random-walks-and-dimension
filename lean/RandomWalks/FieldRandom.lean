import RandomWalks.FieldGrowth

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]

/-- Uniform sampling, with probabilities written as ratios of cardinalities. -/
def chance {D : Type*} (P : D → Prop) := (Nat.card {x : D // P x} : ℝ) / Nat.card D

lemma onto_count (φ : A →* B) (hφ : Function.Surjective φ) (P : B → Prop) :
    Nat.card {a : A // P (φ a)} * Nat.card B ≤ Nat.card {b : B // P b} * Nat.card A := by
  choose lift hl using hφ
  let code (p : {a : A // P (φ a)} × B) : {b : B // P b} × A :=
    (⟨φ p.1,p.1.property⟩,lift p.2 * (lift (φ p.1))⁻¹ * p.1.val)
  have hinj : Function.Injective code := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨hc,he⟩ := Prod.mk.inj h
    have hp : φ a = φ b := congrArg Subtype.val hc
    have hx : x = y := by
      have ht := congrArg φ he
      simp only [map_mul,map_inv,hl,mul_assoc,inv_mul_cancel,mul_one] at ht
      exact ht
    change lift x * (lift (φ a))⁻¹ * a.val = lift y * (lift (φ b))⁻¹ * b.val at he
    rw [hx,hp] at he
    exact Prod.ext (Subtype.ext (mul_left_cancel he)) hx
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective code hinj

lemma onto (φ : A →* B) (hφ : Function.Surjective φ) (P : B → Prop) :
    chance (fun a => P (φ a)) ≤ chance P := by
  unfold chance
  have ha : (0:ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hb : (0:ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast onto_count φ hφ P

omit [Group B] in
lemma permute (t : B → B) (ht : Function.Injective t) (P : B → Prop) :
    chance (fun b => P (t b)) ≤ chance P := by
  let r : {b : B // P (t b)} → {b : B // P b} := fun x => ⟨t x,x.property⟩
  have h : Function.Injective r := fun _ _ h => Subtype.ext (ht (congrArg Subtype.val h))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective r h

variable {κ ι : Type*} {F : Type*} [Field F]

def select (F : Type*) [Field F] (i : ι → κ) : (κ → Fˣ) →* (ι → Fˣ) where
  toFun a := a ∘ i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem select_onto (F : Type*) [Field F] {i : ι → κ} (hi : Function.Injective i) :
    Function.Surjective (select F i) := by
  intro a
  refine ⟨Function.extend i a (fun _ => 1),?_⟩
  exact funext fun x => hi.extend_apply a (fun _ => 1) x

end RandomWalks.Fields
