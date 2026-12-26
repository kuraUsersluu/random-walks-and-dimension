import RandomWalks.ShearMarks

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

open Fields

variable {q : ℕ} {g h : Fin q → Aut F}
  {R T : Type*} [Field R] [Algebra R F]
  {V : Submodule R (Plane F)} {U : Fin q → Submodule R (Plane F)}
  {z : T → Plane F} {tag : T → Option (Fin q)} {S : Set T}

lemma direct_of_combine {t : F} {b : Fin q → F}
    (ha : Function.Injective (combine g h V U t b))
    (h₀ : ∀ s ∈ S, tag s = none → z s ∈ V)
    (h₁ : ∀ s ∈ S, ∀ i, tag s = some i →
      ∃ u ∈ U i, chain g h t b (i.val+1) u = z s) :
    Direct R z tag S := by
  intro f hf hs
  have hV : piece R z tag S none ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨hs,h⟩,rfl⟩
    exact h₀ s hs h
  have hU (i : Fin q) : piece R z tag S (some i) ≤
      (U i).map ((chain g h t b (i.val+1)).toLinearMap.restrictScalars R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨hs,h⟩,rfl⟩
    exact Submodule.mem_map.mpr (h₁ s hs i h)
  have hex (i : Fin q) : ∃ u : U i, chain g h t b (i.val+1) u = f (some i) := by
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp (hU i (hf _))
    exact ⟨⟨u,hu⟩,he⟩
  choose u hu using hex
  let v : V := ⟨f none,hV (hf _)⟩
  have he : (v,u) = (0 : Input V U) := by
    apply ha
    rw [map_zero]
    change f none + (∑ i, chain g h t b (i.val+1) (u i)) = 0
    rw [Fintype.sum_option] at hs
    simp only [hu]
    exact hs
  rintro (_|i)
  · exact congrArg (fun w : Input V U => (w.1 : Plane F)) he
  · have ht : (u i : Plane F) = 0 :=
      congrArg (fun w : Input V U => (w.2 i : Plane F)) he
    rw [←hu,ht,map_zero]

/-- The linear part at the beginning of a block need not be the identity. -/
lemma initial {ι : Type*} [Fintype ι] {c : T → ι}
    (h : Direct R z c S) (A : Aut F) :
    Direct R (fun s => A (z s)) c S := by
  intro f hf hs
  have hg (i : ι) : piece R (fun s => A (z s)) c S i ≤
      (piece R z c S i).map (A.toLinearMap.restrictScalars R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨hs,hi⟩,rfl⟩
    exact Submodule.mem_map.mpr ⟨z s,piece_mem hs hi,rfl⟩
  have hex (i : ι) : ∃ x ∈ piece R z c S i, A x = f i :=
    Submodule.mem_map.mp (hg _ (hf i))
  choose g hg he using hex
  have hh : ∑ i, g i = 0 := by
    apply A.injective
    rw [map_sum,map_zero]
    simp only [he]
    exact hs
  intro i
  rw [←he,h g hg hh i,map_zero]

end RandomWalks.Shears
