import RandomWalks.ShearChoice

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

open Fields

lemma sum_dimensions {R ι T E : Type*} [Field R] [AddCommGroup E] [Module R E]
    [Fintype T] [Fintype ι] (v : T → E) (c : T → ι) :
    ∑ i, finrank R (piece R v c Set.univ i) ≤ Fintype.card T := by
  have h (i : ι) : finrank R (piece R v c Set.univ i) ≤
      (univ.filter (fun s => c s = i)).card := by
    let f := fun s : {s : T // c s = i} => v s.1
    have he : piece R v c Set.univ i = Submodule.span R (Set.range f) := by
      unfold piece
      congr 1
      ext a
      exact ⟨fun ⟨s,⟨_,hs⟩,he⟩ => ⟨⟨s,hs⟩,he⟩,
        fun ⟨s,he⟩ => ⟨s.1,⟨Set.mem_univ _,s.2⟩,he⟩⟩
    rw [he]
    simpa only [rank,Fintype.card_subtype] using rank_le R f
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  simpa using sum_fiberwise (univ : Finset T) c (fun _ => (1:ℕ))

/-- Data in one block. The local vector v is computed with the
linear part reset to the identity at the start of each piece.
The q gaps have q distinguished last shears and r earlier ones. -/
structure Test (R F κ : Type*) [Field F] where
  n : ℕ
  q : ℕ
  r : ℕ
  tag : Fin n → Option (Fin q)
  v : Fin n → Plane F
  m : Fin r ⊕ Fin q → κ → R
  g : (Fin r → F) → F → Fin q → Aut F
  h : Fin q → Aut F

namespace Test
variable {R κ : Type*} [Field R] [Algebra R F] [Fintype κ]
    (B : Test R F κ)

def vectors (p : F × (κ → F)) (s : Fin B.n) : Plane F :=
  let x := samples F B.m p
  match B.tag s with
  | none => B.v s
  | some i => chain (B.g x.1 x.2.1) B.h x.2.1 x.2.2 (i.val+1) (B.v s)

def fail (p : F × (κ → F)) := ¬Direct R (B.vectors p) B.tag Set.univ

omit [Fintype κ] in
lemma simple_bound {d : ℕ} (hd : 2*B.n ≤ d) :
    2*(finrank R (piece R B.v B.tag Set.univ none) +
       ∑ i, finrank R (piece R B.v B.tag Set.univ (some i))) ≤ d := by
  have h := sum_dimensions (R := R) B.v B.tag
  rw [Fintype.sum_option,Fintype.card_fin] at h
  exact le_trans (Nat.mul_le_mul_left _ h) hd

end Test

end RandomWalks.Shears
