import RandomWalks.FieldPieces

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable (R : Type*) [Field R] {T E ι : Type*} [AddCommGroup E] [Module R E]
  [Fintype ι] (v : T → E) (c : ℕ → T → ι)

def Nested : Prop := ∀ (j : ℕ) (s t : T), c j s = c j t → c (j+1) s = c (j+1) t

/-- A retained position belongs to no block whose children have
a nontrivial relation. The labels may be reused at different levels. -/
def Kept (t : T) : Prop :=
  ∀ j, Direct R v (c j) {s | c (j+1) s = c (j+1) t}

variable {R c v}

lemma descend {A : Type*} [Fintype A] {u : A → T} (hu : ∀ a, Kept R v c (u a))
    (hn : Nested c) (g : A → R) (j : ℕ)
    (hz : ∀ a, ∑ b with c (j+1) (u b) = c (j+1) (u a), g b • v (u b) = 0) :
    ∀ a, ∑ b with c j (u b) = c j (u a), g b • v (u b) = 0 := by
  intro a
  let S := univ.filter (fun b => c (j+1) (u b) = c (j+1) (u a))
  let f := fun i => ∑ b ∈ S with c j (u b) = i, g b • v (u b)
  have ht : ∑ i, f i = 0 := by
    unfold f
    exact (sum_fiberwise S (fun b => c j (u b)) (fun b => g b • v (u b))).trans (hz a)
  have hp (i : ι) : f i ∈ piece R v (c j) {s | c (j+1) s = c (j+1) (u a)} i := by
    apply Submodule.sum_mem
    intro b hb
    obtain ⟨hb,hi⟩ := mem_filter.mp hb
    have ht : c (j+1) (u b) = c (j+1) (u a) := (mem_filter.mp hb).2
    exact Submodule.smul_mem _ _ (piece_mem (R := R) (v := v) (c := c j)
      (S := {s | c (j+1) s = c (j+1) (u a)}) (t := u b) ht hi)
  have he := hu a j f hp ht (c j (u a))
  have hs : S.filter (fun b => c j (u b) = c j (u a)) =
      univ.filter (fun b => c j (u b) = c j (u a)) := by
    ext b
    simp only [S,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (hn j _ _)
  unfold f at he
  rwa [hs] at he

/-- A relation on the retained positions descends to singletons.
Consequently those positions give linearly independent vectors. -/
theorem independent {A : Type*} [Fintype A] {u : A → T} (hi : Function.Injective u)
    (hu : ∀ a, Kept R v c (u a)) (hn : Nested c) (h₀ : Function.Injective (c 0))
    (h₁ : ∃ J, ∀ s t, c J s = c J t) (hv : ∀ t, v t ≠ 0) :
    LinearIndependent R (v ∘ u) := by
  obtain ⟨J,hJ⟩ := h₁
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  simp only [Function.comp_apply] at hg
  have h (j : ℕ) (hj : j ≤ J) :
      ∀ x, ∑ y with c j (u y) = c j (u x), g y • v (u y) = 0 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro x
      rw [filter_true_of_mem (fun b _ => hJ (u b) (u x))]
      exact hg
    | of_succ j hj ih => exact descend hu hn g j ih
  have he : univ.filter (fun y => c 0 (u y) = c 0 (u a)) = {a} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact (h₀.comp hi).eq_iff
  have ht := h 0 (Nat.zero_le J) a
  rw [he,sum_singleton] at ht
  exact (smul_eq_zero.mp ht).resolve_right (hv _)

variable [Fintype T]

def rank (R : Type*) [Field R] [Module R E] (v : T → E) :=
  finrank R (Submodule.span R (Set.range v))

theorem rank_kept (hn : Nested c) (h₀ : Function.Injective (c 0))
    (h₁ : ∃ J, ∀ s t, c J s = c J t) (hv : ∀ t, v t ≠ 0) :
    Fintype.card {t : T // Kept R v c t} ≤ rank R v := by
  let A := {t : T // Kept R v c t}
  let u : A → T := Subtype.val
  have hi : LinearIndependent R (v ∘ u) :=
    independent Subtype.val_injective (fun a => a.property) hn h₀ h₁ hv
  let W := Submodule.span R (Set.range v)
  haveI : Module.Finite R W := Module.Finite.span_of_finite R (Set.finite_range v)
  let w : A → W := fun a => ⟨v (u a),Submodule.subset_span ⟨u a,rfl⟩⟩
  have hw : LinearIndependent R w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    apply Fintype.linearIndependent_iff.mp hi
    have he := congrArg W.subtype hg
    rw [map_sum,map_zero] at he
    simp only [map_smul] at he
    exact he
  exact hw.fintype_card_le_finrank

end RandomWalks.Fields
