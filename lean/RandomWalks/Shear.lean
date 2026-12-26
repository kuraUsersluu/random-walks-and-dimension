import RandomWalks.FieldProducts

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

abbrev Plane (F : Type*) := F × F
abbrev Aut (F : Type*) [Field F] := Plane F ≃ₗ[F] Plane F

/-- Determinant with the direction (1,t). -/
def det (t : F) (v : Plane F) := v.2 - t*v.1

def step (t b : F) (v : Plane F) : Plane F :=
  (v.1 + b*det t v, v.2 + b*det t v*t)

lemma unchanged (t b : F) (v : Plane F) : det t (step t b v) = det t v := by
  simp only [step,det]
  ring

lemma compose (t a b : F) (v : Plane F) :
    step t a (step t b v) = step t (a+b) v := by
  apply Prod.ext
  · change (step t b v).1 + a * det t (step t b v) = _
    rw [unchanged]
    simp only [step]
    ring
  · change (step t b v).2 + a * det t (step t b v)*t = _
    rw [unchanged]
    simp only [step]
    ring

lemma zero (t : F) (v : Plane F) : step t 0 v = v := by simp [step]

def shear (t b : F) : Aut F where
  toFun := step t b
  invFun := step t (-b)
  left_inv x := by rw [compose,neg_add_cancel,zero]
  right_inv x := by rw [compose,add_neg_cancel,zero]
  map_add' x y := by
    apply Prod.ext <;> simp only [step,det,Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a x := by
    apply Prod.ext <;>
      simp only [step,det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

lemma shear_apply (t b : F) (v : Plane F) : shear t b v = step t b v := rfl

lemma unique_direction {t s : F} {v : Plane F} (hv : v ≠ 0)
    (ht : det t v = 0) (hs : det s v = 0) : t = s := by
  have h₁ : v.1 ≠ 0 := by
    intro hx
    apply hv
    apply Prod.ext hx
    rw [det,hx,mul_zero,sub_zero] at ht
    exact ht
  exact mul_right_cancel₀ h₁ ((sub_eq_zero.mp ht).symm.trans (sub_eq_zero.mp hs))

lemma unique_step {t a b : F} {v : Plane F}
    (ht : det t v ≠ 0) (he : shear t a v = shear t b v) : a = b :=
  mul_right_cancel₀ ht (add_left_cancel (show v.1 + a * det t v = v.1 + b * det t v
    from congrArg Prod.fst he))

lemma involutive [CharP F 2] (t b : F) (v : Plane F) :
    shear t b (shear t b v) = v := by
  have h : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  rw [shear_apply,shear_apply,compose,←two_mul,h,zero_mul,zero]

end RandomWalks.Shears
