import RandomWalks.ShearChain

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {q : ℕ} (g h : Fin q → Aut F)
  {R : Type*} [Field R] [Algebra R F]
  (V : Submodule R (Plane F)) (U : Fin q → Submodule R (Plane F))

lemma determine {t : F} {b b' : Fin q → F} {u : Input V U} {i : Fin q}
    (ha : combine g h V U t b u = 0) (hb : combine g h V U t b' u = 0)
    (hl : ∀ j > i, (u.2 j : Plane F) = 0)
    (hd : det t (h i (u.2 i)) ≠ 0) (he : ∀ j, j ≠ i → b j = b' j) :
    b = b' := by
  have ht : ∑ j ∈ univ.erase i, chain g h t b (j.val+1) (u.2 j) =
      ∑ j ∈ univ.erase i, chain g h t b' (j.val+1) (u.2 j) := by
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hj|hj
    · rw [before g h t he _ (show j.val+1 ≤ i.val from hj)]
    · rw [hl j hj,map_zero,map_zero]
  have hs : ∑ j, chain g h t b (j.val+1) (u.2 j) =
      ∑ j, chain g h t b' (j.val+1) (u.2 j) :=
    add_left_cancel (show (u.1 : Plane F) + _ = (u.1 : Plane F) + _ from ha.trans hb.symm)
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i),ht,
    chain_apply,chain_apply,before g h t he i.val le_rfl] at hs
  have he' := (chain g h t b' i.val).injective (add_left_cancel hs)
  have hv : b i = b' i := unique_step hd ((g i).injective he')
  exact funext fun j => if h : j = i then by rw [h,hv] else he j h

lemma relation {t : F} {b : Fin q → F} (ha : ¬Function.Injective (combine g h V U t b)) :
    ∃ u, u ≠ 0 ∧ combine g h V U t b u = 0 := by
  by_contra! hn
  apply ha
  exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u hu => by
    by_contra he
    exact hn u he hu)

/-- The product before a designated last shear may depend on the common
parameter t. Earlier shears in that gap are included here. -/
def Bad (g : F → Fin q → Aut F) (p : F × (Fin q → F)) :=
  ¬Function.Injective (combine (g p.1) h V U p.1 p.2)

end RandomWalks.Shears
