import RandomWalks.RecordStop

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {t A χ γ : ℝ}

/-- Keep separate the stationary weight f and the terminal weight g.
The vector F compares g to f after each of the first N steps. -/
structure Clip (D : L2 U →L[ℝ] L2 U) (N : ℕ) (t A χ γ : ℝ) where
  S : Finset U
  f : L2 U
  g : L2 U
  F : L2 U
  pos : ∀ x ∈ S, 0 < val f x
  nonneg_f : ∀ x, 0 ≤ val f x
  nonneg_g : ∀ x, 0 ≤ val g x
  nonneg : ∀ x, 0 ≤ val F x
  unit : ‖cut S f‖ = 1
  off : ‖f - cut S f‖ ≤ t
  err : ‖D f-f‖ ≤ t
  sub : ∀ x ∈ S, val (D f) x ≤ (1+χ)*val f x
  close : ‖f-g‖ ≤ γ
  le : ∀ x, val g x ≤ val f x
  dom : ∀ i ≤ N, ∀ x, val g x ≤ val ((D^i) F) x
  upper : ∀ i ≤ N, ∀ x, val ((D^i) F) x ≤ A*val f x

theorem make_clip (hχ : 0 < χ) (ht : 0 < t) (ht' : t ≤ 1)
    (f g F : L2 U) (hf : ∀ x, 0 ≤ val f x) (hg' : ∀ x, 0 ≤ val g x)
    (hF : ∀ x, 0 ≤ val F x) (hu : 1 ≤ ‖f‖) (he : ‖D f-f‖ ≤ t/2)
    (he' : ‖D f-f‖ ≤ χ*(t/4)) (hc : ‖f-g‖ ≤ γ/2) (hl : ∀ x, val g x ≤ val f x)
    (hd : ∀ i ≤ N, ∀ x, val g x ≤ val ((D^i) F) x)
    (hb : ∀ i ≤ N, ∀ x, val ((D^i) F) x ≤ A*val f x) :
    Nonempty (Clip D N t A χ γ) := by
  obtain ⟨S,hS,hcut⟩ := good_cut hf hχ (by positivity : 0 < t/4) he'
  have hn : 1/2 ≤ ‖cut S f‖ := by
    linarith only [norm_sub_norm_le f (cut S f),hu,hcut,ht']
  have hp : 0 < ‖cut S f‖ := by linarith
  let z := ‖cut S f‖⁻¹
  have hz := inv_pos.mpr hp
  have zu : z ≤ 2 := by unfold z; rw [inv_le_iff_one_le_mul₀ hp]; linarith
  have eq : cut S (z • f) = z • cut S f := by
    ext x
    by_cases hx : x ∈ S
    · rw [cut_mem _ hx,smul_apply,smul_apply,cut_mem _ hx]
    · rw [cut_out _ _ _ hx,smul_apply,cut_out _ _ _ hx,mul_zero]
  refine ⟨⟨S,z • f,z • g,z • F,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact mul_pos hz (hS x hx).1
  · intro x; exact mul_nonneg hz.le (hf _)
  · intro x; exact mul_nonneg hz.le (hg' _)
  · intro x; exact mul_nonneg hz.le (hF _)
  · rw [eq,norm_smul,Real.norm_of_nonneg hz.le]
    exact inv_mul_cancel₀ hp.ne'
  · rw [eq,←smul_sub,norm_smul,Real.norm_of_nonneg hz.le]
    exact (mul_le_mul zu hcut (norm_nonneg _) (by norm_num)).trans (by linarith)
  · rw [map_smul,←smul_sub,norm_smul,Real.norm_of_nonneg hz.le]
    exact (mul_le_mul zu he (norm_nonneg _) (by norm_num)).trans (by linarith)
  · intro x hx
    rw [map_smul,smul_apply,smul_apply,mul_left_comm (1+χ)]
    exact mul_le_mul_of_nonneg_left (hS x hx).2 hz.le
  · rw [←smul_sub,norm_smul,Real.norm_of_nonneg hz.le]
    exact (mul_le_mul zu hc (norm_nonneg _) (by norm_num)).trans (by linarith)
  · intro x; exact mul_le_mul_of_nonneg_left (hl x) hz.le
  · intro i hi x
    rw [map_smul]
    exact mul_le_mul_of_nonneg_left (hd i hi x) hz.le
  · intro i hi x
    rw [map_smul,smul_apply,smul_apply,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (hb i hi x) hz.le

namespace Clip
variable (w : Clip D N t A χ γ)

lemma finite_norm : ∑ x : w.S, val w.f x ^ 2 = 1 := by
  rw [Finset.sum_coe_sort (f := fun x => val w.f x ^ 2),←cut_norm,w.unit,one_pow]

def r (x : w.S) : ℝ := val w.f x / max (val w.f x) (val (D w.f) x)

lemma denom (x : w.S) : 0 < max (val w.f x) (val (D w.f) x) :=
  (w.pos x x.property).trans_le (le_max_left _ _)

lemma r_pos (x : w.S) : 0 < w.r x := div_pos (w.pos x x.property) (w.denom x)

lemma r_le (x : w.S) : w.r x ≤ 1 := (div_le_one (w.denom x)).mpr (le_max_left _ _)

lemma r_lower (hχ : 0 < χ) (x : w.S) : 1/(1+χ) ≤ w.r x := by
  rw [r,div_le_div_iff₀ (by positivity) (w.denom x),one_mul,mul_comm]
  exact max_le (le_mul_of_one_le_left (w.pos x x.property).le (by linarith)) (w.sub x x.property)

lemma r_bound (x : w.S) : w.r x * val (D w.f) x ≤ val w.f x := by
  apply (mul_le_mul_of_nonneg_left (le_max_right (val w.f x) (val (D w.f) x))
    (w.r_pos x).le).trans_eq
  exact div_mul_cancel₀ _ (w.denom x).ne'

def base (x y : w.S) : ℝ := H D 1 x y * w.r x * w.r y

variable (hd : ∀ x y, 0 ≤ H D 1 x y)
include hd

lemma base_nonneg (x y : w.S) : 0 ≤ w.base x y :=
  mul_nonneg (mul_nonneg (hd _ _) (w.r_pos x).le) (w.r_pos y).le

lemma base_upper (x y : w.S) : w.base x y ≤ H D 1 x y :=
  (mul_le_of_le_one_right (mul_nonneg (hd _ _) (w.r_pos x).le) (w.r_le y)).trans
    (mul_le_of_le_one_right (hd _ _) (w.r_le x))

lemma base_lower (hχ : 0 < χ) (x y : w.S) :
    H D 1 x y / (1+χ)^2 ≤ w.base x y := by
  rw [base,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul (w.r_lower hχ x)
    (w.r_lower hχ y) (by positivity) (w.r_pos _).le) (hd x y))
  field_simp
  exact le_rfl

lemma base_le (x : w.S) : (∑ y : w.S, w.base x y * val w.f y) ≤ val w.f x := by
  apply le_trans _ (w.r_bound x)
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_lower hd w.nonneg_f w.S x) (w.r_pos x).le)
  rw [←Finset.sum_coe_sort (f := fun y => H D 1 x y * val w.f y),mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [base, mul_comm (H D 1 x y),←mul_assoc (w.r x) (H D 1 x y) (val w.f y)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg (w.r_pos x).le (hd _ _)) (w.r_le y)) (w.pos _ y.property).le

omit hd
def chain (hD : D.IsSymmetric) (hd : ∀ x y, 0 ≤ H D 1 x y) :
    Compression w.S := by
  classical
  let r := fun x : w.S => (val w.f x - ∑ y : w.S, w.base x y * val w.f y) / val w.f x
  refine {
    Q := fun x y => w.base x y + if x = y then r x else 0
    f := fun x => val w.f x
    lam := 1
    nonneg := ?_
    symm := ?_
    pos := fun x => w.pos x x.property
    norm := w.finite_norm
    half := by norm_num
    le_one := le_rfl
    eigen := ?_ }
  · intro x y
    refine add_nonneg (w.base_nonneg hd _ _) ?_
    split
    · exact div_nonneg (sub_nonneg.mpr (w.base_le hd x)) (w.pos x x.property).le
    · exact le_rfl
  · intro x y
    have t : w.base x y = w.base y x := by rw [base,base,H_symm hD]; ring
    by_cases h : x = y
    · rw [h]
    · rw [t,if_neg h,if_neg (Ne.symm h)]
  · intro x
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
      one_mul]
    unfold r
    rw [div_mul_cancel₀ _ (w.pos x x.property).ne']
    ring


end Clip
end Interval
end Counting
end RandomWalks
