import RandomWalks.Shear

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {q : ℕ} (g h : Fin q → Aut F)

/-- The fixed invertible changes of coordinates on the two sides
of a fresh shear may be different at every separating step.
The product acts on column vectors, with new factors on the right. -/
def chain (t : F) (b : Fin q → F) : ℕ → Aut F
  | 0 => LinearEquiv.refl F _
  | j+1 => if hj : j < q then
      (h ⟨j,hj⟩).trans ((shear t (b ⟨j,hj⟩)).trans
        ((g ⟨j,hj⟩).trans (chain t b j))) else chain t b j

lemma chain_apply (t : F) (b : Fin q → F) (i : Fin q) (v : Plane F) :
    chain g h t b (i.val+1) v =
      chain g h t b i.val (g i (shear t (b i) (h i v))) := by
  rw [chain,dif_pos i.isLt]
  rfl

lemma before {i : Fin q} {b b' : Fin q → F} (t : F) (he : ∀ j, j ≠ i → b j = b' j)
    (n : ℕ) (hn : n ≤ i.val) : chain g h t b n = chain g h t b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hq : n < q := by omega
    have hi : (⟨n,hq⟩ : Fin q) ≠ i := by
      intro he
      have : n = i.val := congrArg Fin.val he
      omega
    rw [chain,chain,dif_pos hq,dif_pos hq,he _ hi,ih (by omega)]

variable {R : Type*} [Field R] [Algebra R F]
    (V : Submodule R (Plane F)) (U : Fin q → Submodule R (Plane F))

abbrev Input := V × ((i : Fin q) → U i)

def combine (t : F) (b : Fin q → F) : Input V U →ₗ[R] Plane F where
  toFun u := (u.1 : Plane F) + ∑ i, chain g h t b (i.val+1) (u.2 i)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,sum_add_distrib]
    abel
  map_smul' a x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
      smul_add,smul_sum,RingHom.id_apply]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro i _
    rw [←IsScalarTower.algebraMap_smul F a,←IsScalarTower.algebraMap_smul F a,map_smul]

lemma direct_rank [Finite F] {t : F} {b : Fin q → F}
    (ha : Function.Injective (combine g h V U t b)) :
    finrank R (combine g h V U t b).range = finrank R V + ∑ i, finrank R (U i) := by
  rw [LinearMap.finrank_range_of_inj ha,finrank_prod,finrank_pi_fintype]

/-- A nonzero relation has a last nonzero coordinate outside the
fixed first summand. -/
lemma pivot {t : F} {b : Fin q → F} {u : Input V U} (hu : u ≠ 0)
    (hz : combine g h V U t b u = 0) :
    ∃ i : Fin q, (u.2 i : Plane F) ≠ 0 ∧ ∀ j > i, (u.2 j : Plane F) = 0 := by
  let S := univ.filter (fun i : Fin q => (u.2 i : Plane F) ≠ 0)
  have hs : S.Nonempty := by
    by_contra he
    have h₀ (i : Fin q) : (u.2 i : Plane F) = 0 :=
      Classical.byContradiction fun hn => he ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    have hs : u.2 = 0 := funext fun i => Subtype.ext (h₀ i)
    change (u.1 : Plane F) + ∑ i, chain g h t b (i.val+1) (u.2 i) = 0 at hz
    simp only [h₀,map_zero,sum_const_zero,add_zero] at hz
    exact hu (Prod.ext (Subtype.ext hz) hs)
  refine ⟨S.max' hs,(mem_filter.mp (S.max'_mem hs)).2,?_⟩
  intro j hj
  by_contra hn
  exact hj.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _,hn⟩))

end RandomWalks.Shears
