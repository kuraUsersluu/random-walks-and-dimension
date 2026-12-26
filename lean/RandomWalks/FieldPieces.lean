import RandomWalks.FieldProbability

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable (R : Type*) [Field R] {T E ι : Type*} [AddCommGroup E] [Module R E]
  [Fintype ι] (v : T → E) (c : T → ι) (S : Set T)

/-- The vectors in S are grouped by c. Each group spans one summand. -/
def piece (i : ι) : Submodule R E :=
  Submodule.span R (v '' {t | t ∈ S ∧ c t = i})

def Direct : Prop :=
  ∀ f : ι → E, (∀ i, f i ∈ piece R v c S i) → ∑ i, f i = 0 → ∀ i, f i = 0

variable {R v c S}

lemma Direct.restrict {A : Set T} (h : Direct R v c S) (ha : A ⊆ S) : Direct R v c A := by
  intro f hf
  apply h
  intro i
  apply Submodule.span_mono _ (hf i)
  exact Set.image_mono fun _ hx => ⟨ha hx.1,hx.2⟩

omit [Fintype ι] in
lemma piece_mem {t : T} (ht : t ∈ S) {i : ι} (hi : c t = i) :
    v t ∈ piece R v c S i :=
  Submodule.subset_span ⟨t,⟨ht,hi⟩,rfl⟩

variable {F : Type*} [Field F] [Algebra R F]
  {V : Submodule R F} {U : ι → Submodule R F} {a : ι → Fˣ}

lemma direct_of_combine {z : T → F} {tag : T → Option ι}
    (ha : Function.Injective (combine V U a))
    (h₀ : ∀ t ∈ S, tag t = none → z t ∈ V)
    (h₁ : ∀ t ∈ S, ∀ i, tag t = some i → ∃ u ∈ U i, (a i : F)*u = z t) :
    Direct R z tag S := by
  intro f hf hs
  have hV : piece R z tag S none ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,⟨ht,h⟩,rfl⟩
    exact h₀ t ht h
  have hU (i : ι) : piece R z tag S (some i) ≤ (U i).map (LinearMap.mulLeft R (a i : F)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,⟨ht,h⟩,rfl⟩
    exact Submodule.mem_map.mpr (h₁ t ht i h)
  have hex (i : ι) : ∃ u : U i, (a i : F)*(u:F) = f (some i) := by
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp (hU i (hf _))
    exact ⟨⟨u,hu⟩,he⟩
  choose u hu using hex
  let v : V := ⟨f none,hV (hf _)⟩
  have he : (v,u) = (0 : V × ((i : ι) → U i)) := by
    apply ha
    rw [map_zero]
    change f none + (∑ i, (a i : F)*(u i : F)) = 0
    rw [Fintype.sum_option] at hs
    simp only [hu]
    exact hs
  rintro (_|i)
  · exact congrArg (fun w : V × ((i : ι) → U i) => (w.1 : F)) he
  · have ht : (u i : F) = 0 :=
      congrArg (fun w : V × ((i : ι) → U i) => (w.2 i : F)) he
    rw [←hu,ht,mul_zero]

/-- Scaling every vector by the same nonzero scalar preserves directness. -/
lemma Direct.scale {z : T → F} (h : Direct R z c S) (u : Fˣ) :
    Direct R (fun t => (u:F)*z t) c S := by
  intro f hf hs
  have hg (i : ι) : piece R (fun t => (u:F)*z t) c S i ≤
      (piece R z c S i).map (LinearMap.mulLeft R (u:F)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,⟨ht,hi⟩,rfl⟩
    exact Submodule.mem_map.mpr ⟨z t,piece_mem ht hi,rfl⟩
  have hex (i : ι) : ∃ x ∈ piece R z c S i, (u:F)*x = f i :=
    Submodule.mem_map.mp (hg _ (hf i))
  choose g hg he using hex
  have hh : ∑ i, g i = 0 := by
    apply mul_left_cancel₀ u.ne_zero
    rw [mul_sum,mul_zero]
    simp only [he]
    exact hs
  intro i
  rw [←he,h g hg hh i,mul_zero]

end RandomWalks.Fields
