import RandomWalks.ShearPivot

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {q : ℕ} (g : F → Fin q → Aut F) (h : Fin q → Aut F)
  {R : Type*} [Field R] [Algebra R F]
  (V : Submodule R (Plane F)) (U : Fin q → Submodule R (Plane F))

/-- One bit records which scalar can be discarded and replaced by r.
Either the direction itself is forced, or the last relevant shear is. -/
def store (i : Fin q) (w : Plane F) (p : F × (Fin q → F)) (r : F) :
    Bool × (F × (Fin q → F)) :=
  if det p.1 w = 0 then (false,r,p.2) else (true,p.1,Function.update p.2 i r)

lemma recover {p p' : F × (Fin q → F)} {r r' : F} {u : Input V U} {i : Fin q}
    (ha : combine (g p.1) h V U p.1 p.2 u = 0) (hb : combine (g p'.1) h V U p'.1 p'.2 u = 0)
    (hi : (u.2 i : Plane F) ≠ 0) (hl : ∀ j > i, (u.2 j : Plane F) = 0)
    (he : store i (h i (u.2 i)) p r = store i (h i (u.2 i)) p' r') :
    p = p' ∧ r = r' := by
  rcases p with ⟨t,b⟩
  rcases p' with ⟨t',b'⟩
  simp only [store] at he
  split at he <;> split at he
  · rename_i ht ht'
    have hw : h i (u.2 i) ≠ 0 := fun he => hi ((h i).injective (he.trans (map_zero _).symm))
    have hd := unique_direction hw ht ht'
    obtain ⟨hr,hb⟩ := Prod.mk.inj (Prod.mk.inj he).2
    exact ⟨Prod.ext hd hb,hr⟩
  · simp at he
  · simp at he
  · rename_i ht _
    obtain ⟨h₀,hc⟩ := Prod.mk.inj (Prod.mk.inj he).2
    subst t'
    have he' : ∀ j, j ≠ i → b j = b' j := by
      intro j hj
      simpa only [Function.update_of_ne hj] using congrFun hc j
    exact ⟨Prod.ext rfl (determine (g t) h V U ha hb hl ht he'),by simpa using congrFun hc i⟩

lemma count [Finite F] :
    Nat.card {p // Bad h V U g p} * Nat.card F ≤
      Nat.card (Input V U) * (2*Nat.card (F × (Fin q → F))) := by
  let B := {p // Bad h V U g p}
  choose v hv hz using fun p : B => relation (g p.val.1) h V U p.property
  let last (u : Input V U) (i : Fin q) :=
    (u.2 i : Plane F) ≠ 0 ∧ ∀ j > i, (u.2 j : Plane F) = 0
  let index (u : Input V U) (he : ∃ i, last u i) := he.choose
  have hex (p : B) : ∃ i, last (v p) i := pivot (g p.val.1) h V U (hv p) (hz p)
  let pick (p : B) := index (v p) (hex p)
  have hl (p : B) : last (v p) (pick p) := (hex p).choose_spec
  let code (p : B × F) :=
    (v p.1, store (pick p.1) (h (pick p.1) ((v p.1).2 (pick p.1))) p.1.val p.2)
  have hinj : Function.Injective code := by
    rintro ⟨p,x⟩ ⟨p',y⟩ he
    obtain ⟨hc,hs⟩ := Prod.mk.inj he
    change v p = v p' at hc
    have hi : pick p = pick p' := by
      unfold pick index
      congr 1
      rw [hc]
    change store (pick p) (h (pick p) ((v p).2 (pick p))) p.val x =
      store (pick p') (h (pick p') ((v p').2 (pick p'))) p'.val y at hs
    rw [←hi,←hc] at hs
    have h₁ := hz p'
    rw [←hc] at h₁
    obtain ⟨hp,hr⟩ := recover g h V U (hz p) h₁ (hl p).1 (hl p).2 hs
    exact Prod.ext (Subtype.ext hp) hr
  have hcode := Nat.card_le_card_of_injective code hinj
  have hb : Nat.card Bool = 2 := by simp
  simpa only [Nat.card_prod,hb] using hcode

end RandomWalks.Shears
