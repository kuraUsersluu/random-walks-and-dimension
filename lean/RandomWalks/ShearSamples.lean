import RandomWalks.ShearRows

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

open Fields

lemma chance_fibers {A B : Type*} [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (P : A → B → Prop) {C : ℝ} (h : ∀ a, chance (P a) ≤ C) :
    chance (fun p : A × B => P p.1 p.2) ≤ C := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  have h₀ : (0:ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have h₁ : (0:ℝ) < Nat.card B := by exact_mod_cast Nat.card_pos
  have he : Nat.card {p : A × B // P p.1 p.2} = ∑ a : A, Nat.card {b : B // P a b} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  rw [chance,he,Nat.card_prod,Nat.cast_mul,div_le_iff₀ (by positivity),Nat.cast_sum]
  have h' := sum_le_sum (s := univ) (fun a _ => (div_le_iff₀ h₁).mp (h a))
  rw [sum_const,nsmul_eq_mul,card_univ,←Nat.card_eq_fintype_card] at h'
  linarith

lemma additive_onto {A B : Type*} [AddGroup A] [AddGroup B] [Finite A] [Finite B]
    (φ : A →+ B) (hφ : Function.Surjective φ) (P : B → Prop) :
    chance (fun a => P (φ a)) ≤ chance P := by
  have h : Function.Surjective (AddMonoidHom.toMultiplicative φ) := by
    intro y
    obtain ⟨x,hx⟩ := hφ y.toAdd
    exact ⟨Multiplicative.ofAdd x, congrArg Multiplicative.ofAdd hx⟩
  exact onto (AddMonoidHom.toMultiplicative φ) h (fun z => P z.toAdd)

variable {q : ℕ} {R ι κ : Type*} [Field R] [Algebra R F] [Fintype ι] [Fintype κ]

/-- Split the independent shear parameters into the earlier parameters
and the last parameter of each gap. The direction is a separate input. -/
def samples (F : Type*) [Field F] [Algebra R F] (m : ι ⊕ Fin q → κ → R) :
    F × (κ → F) →+ (ι → F) × F × (Fin q → F) where
  toFun p := (fun j => rowMap F m p.2 (.inl j),p.1,fun i => rowMap F m p.2 (.inr i))
  map_zero' := by simp; exact ⟨rfl,rfl⟩
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply]; rfl

lemma samples_onto (F : Type*) [Field F] [Algebra R F] {m : ι ⊕ Fin q → κ → R}
    (hm : LinearIndependent R m) : Function.Surjective (samples F m) := by
  rintro ⟨u,t,b⟩
  obtain ⟨x,hx⟩ := row_onto F hm (Sum.elim u b)
  exact ⟨(t,x),Prod.ext (funext fun j => congrFun hx (.inl j))
    (Prod.ext rfl (funext fun i => congrFun hx (.inr i)))⟩

theorem sampled_bound [Finite F] {m : ι ⊕ Fin q → κ → R}
    (hm : LinearIndependent R m)
    (g : (ι → F) → F → Fin q → Aut F) (h : Fin q → Aut F)
    (V : Submodule R (Plane F)) (U : Fin q → Submodule R (Plane F))
    (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : 2*(finrank R V + ∑ i, finrank R (U i)) ≤ d) :
    chance (fun p : F × (κ → F) =>
      Bad h V U (g (samples F m p).1) (samples F m p).2) ≤
      (2:ℝ)^((1:ℝ)-d/2) := by
  exact (additive_onto (samples F m) (samples_onto F hm)
    (fun x => Bad h V U (g x.1) x.2)).trans
      (chance_fibers (fun u => Bad h V U (g u)) fun u => direct_sum (g u) h V U hR hF hd)

end RandomWalks.Shears
