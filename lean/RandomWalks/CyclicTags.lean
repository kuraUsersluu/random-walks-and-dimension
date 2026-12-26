import RandomWalks.LawMarginal
import Mathlib.Data.ZMod.Basic

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! For a law with weights in multiples of 1/D, two tags per unit of
multiplicity will give an unweighted graph of degree 2D. -/
abbrev Tags (D : ℕ) := Multiplicative (ZMod (4*D+1))

namespace Tags
open Multiplicative
variable {D : ℕ}

def point (D i : ℕ) : Tags D := ofAdd (i : ZMod (4*D+1))

lemma point_add (a b : ℕ) :
    point D (a+b) = point D a * point D b := by
  simp only [point,Nat.cast_add,ofAdd_add]

lemma point_zero : point D 0 = 1 := by simp [point]

lemma point_full (y : Tags D) : ∃ i : ℕ, point D i = y := by
  exact ⟨y.toAdd.val, by rw [point,ZMod.natCast_zmod_val]; rfl⟩

lemma point_inj {a b : ℕ} (ha : a < 4*D+1) (hb : b < 4*D+1)
    (he : point D a = point D b) : a=b := by
  have h : (a:ZMod (4*D+1)) = b := ofAdd.injective he
  have h' := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at h'

lemma point_ne {i : ℕ} (hp : 0 < i) (hD : i ≤ 2*D) : point D i ≠ 1 := by
  intro h
  rw [←point_zero (D := D)] at h
  exact hp.ne' (point_inj (by omega) (by omega) h)

def signed (D : ℕ) (p : ℕ × Bool) : Tags D :=
  if p.2 then point D (p.1+1) else (point D (p.1+1))⁻¹

lemma opposite {i j : ℕ} (hi : i < D) (hj : j < D) :
    point D (i+1) ≠ (point D (j+1))⁻¹ := by
  intro h
  apply point_ne (i := i+1+(j+1)) (D := D) (by omega) (by omega)
  rw [point_add,h,inv_mul_cancel]

def row (D k : ℕ) : Finset (Tags D) :=
  (range k ×ˢ (univ : Finset Bool)).image (signed D)

lemma row_mem {k i : ℕ} (b : Bool) (hi : i < k) :
    signed D (i,b) ∈ row D k :=
  mem_image.mpr ⟨(i,b),mem_product.mpr ⟨mem_range.mpr hi,mem_univ _⟩,rfl⟩

lemma row_card {k : ℕ} (hk : k ≤ D) : (row D k).card = 2*k := by
  have hu : Set.InjOn (signed D) ↑(range k ×ˢ (univ : Finset Bool)) := by
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb he
    have ha' : a < k := mem_range.mp (mem_product.mp ha).1
    have hb' : b < k := mem_range.mp (mem_product.mp hb).1
    have hp : point D (a+1) = point D (b+1) → a = b := by
      intro h
      have he' := point_inj (by omega) (by omega) h
      omega
    cases u <;> cases v <;> simp [signed] at he ⊢
    · exact hp he
    · exact (opposite (D := D) (i := b) (j := a) (by omega) (by omega)) he.symm
    · exact (opposite (D := D) (i := a) (j := b) (by omega) (by omega)) he
    · exact hp he
  rw [row,card_image_of_injOn hu,card_product,card_range,card_univ,Fintype.card_bool,mul_comm]

lemma row_inv {k : ℕ} {x : Tags D} (hx : x ∈ row D k) : x⁻¹ ∈ row D k := by
  obtain ⟨⟨i,b⟩,hm,rfl⟩ := mem_image.mp hx
  have ht : i < k := mem_range.mp (mem_product.mp hm).1
  have h := row_mem (D := D) (!b) ht
  cases b <;> simpa [signed] using h

lemma one_not_mem {k : ℕ} (hk : k ≤ D) : 1 ∉ row D k := by
  intro h
  obtain ⟨⟨i,b⟩,hm,he⟩ := mem_image.mp h
  have ht : i < k := mem_range.mp (mem_product.mp hm).1
  apply point_ne (D := D) (i := i+1) (by omega) (by omega)
  cases b <;> simpa [signed] using he

lemma first_two {k : ℕ} (hk : 2 ≤ k) : point D 1 ∈ row D k ∧ point D 2 ∈ row D k :=
  ⟨row_mem (D := D) (i := 0) true (by omega), row_mem (D := D) (i := 1) true (by omega)⟩

end Tags

end RandomWalks
