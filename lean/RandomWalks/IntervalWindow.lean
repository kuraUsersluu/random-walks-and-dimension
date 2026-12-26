import RandomWalks.IntervalKernel

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2

namespace Interval
variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {δ M : ℝ}

/-- A finite approximate eigenvector and a vector dominating it at
all times up to N. Neither is assumed to be an exact eigenvector. -/
structure Window (D : L2 U →L[ℝ] L2 U) (N : ℕ) (δ M : ℝ) where
  S : Finset U
  f : L2 U
  F : L2 U
  off : ∀ x ∉ S, val f x = 0
  pos : ∀ x ∈ S, 0 < val f x
  unit : ‖f‖ = 1
  sub : ∀ x ∈ S, val (D f) x ≤ (1+δ)*val f x
  err : ‖D f-f‖ ≤ δ
  nonneg : ∀ x, 0 ≤ val F x
  dom : ∀ i ≤ N, ∀ x, val f x ≤ val ((D^i) F) x
  bd : ∀ i ≤ N, ‖(D^i) F‖ ≤ M

theorem make_window (hd : ∀ x y, 0 ≤ H D 1 x y) (hn : ‖D‖ ≤ 2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (g G : L2 U) (hg : ∀ x, 0 ≤ val g x) (hG : ∀ x, 0 ≤ val G x)
    (ht : 1 ≤ ‖g‖) (he : ‖D g-g‖ ≤ δ*(δ/16))
    (hu : ∀ i ≤ N, ∀ x, val g x ≤ val ((D^i) G) x)
    (hM : ∀ i ≤ N, ‖(D^i) G‖ ≤ M) : Nonempty (Window D N δ (2*M)) := by
  obtain ⟨S,hS,hcut⟩ := good_cut hg hδ (by positivity : 0 < δ/16) he
  let v := cut S g
  have h0 : 1/2 ≤ ‖v‖ := by
    have t := norm_sub_norm_le g v
    change ‖g-v‖ ≤ _ at hcut
    linarith only [ht,t,hcut,hδ']
  have vp : 0 < ‖v‖ := by linarith
  let z := ‖v‖⁻¹
  have zp := inv_pos.mpr vp
  have zt : z ≤ 2 := by
    unfold z
    rw [inv_le_iff_one_le_mul₀ vp]
    linarith only [h0]
  have ve : ‖D v-v‖ ≤ δ/2 := by
    have t := D.le_opNorm (g-v)
    rw [map_sub] at t
    have h := dist_triangle (D v) (D g) v
    rw [dist_comm (D v) (D g)] at h
    have k := dist_triangle (D g) g v
    simp only [dist_eq_norm] at h k
    change ‖g-v‖ ≤ _ at hcut
    linarith only [h,k,t,mul_le_mul_of_nonneg_right hn (norm_nonneg (g-v)),hcut,he,hδ,
      mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ δ/16)]
  refine ⟨⟨S,z • v,z • G,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [smul_apply,show val v x = 0 from cut_out S g x hx,mul_zero]
  · intro x hx
    rw [smul_apply,show val v x = val g x from cut_mem _ hx]
    exact mul_pos zp (hS x hx).1
  · rw [norm_smul,Real.norm_of_nonneg zp.le,inv_mul_cancel₀ vp.ne']
  · intro x hx
    rw [map_smul,smul_apply,smul_apply,show val v x = val g x from cut_mem _ hx,
      mul_left_comm (1+δ)]
    exact mul_le_mul_of_nonneg_left
      ((action_mono hd (cut_le S hg) x).trans (hS x hx).2) zp.le
  · rw [map_smul,←smul_sub,norm_smul,Real.norm_of_nonneg zp.le]
    exact (mul_le_mul zt ve (norm_nonneg _) (by norm_num)).trans (by linarith)
  · intro x
    rw [smul_apply]; exact mul_nonneg zp.le (hG _)
  · intro i hi x
    rw [map_smul,smul_apply,smul_apply]
    exact mul_le_mul_of_nonneg_left ((cut_le S hg x).trans (hu i hi x)) zp.le
  · intro i hi
    rw [map_smul,norm_smul,Real.norm_of_nonneg zp.le]
    exact mul_le_mul zt (hM i hi) (norm_nonneg _) (by norm_num)

namespace Window
variable (w : Window D N δ M)

lemma nonneg_f (x : U) : 0 ≤ val w.f x := by
  by_cases hx : x ∈ w.S
  · exact (w.pos _ hx).le
  · exact (w.off _ hx).ge

lemma finite_norm : ∑ x : w.S, val w.f x ^ 2 = 1 := by
  rw [Finset.sum_coe_sort (f := fun i => val w.f i ^ 2)]
  have t := inner_of_finite w.off w.f
  rw [real_inner_self_eq_norm_sq,w.unit,one_pow] at t
  simpa only [sq] using t.symm

def base (x y : w.S) : ℝ := H D 1 x y / (1+δ)

variable (hd : ∀ x y, 0 ≤ H D 1 x y) (hδ : 0 < δ)
include hd hδ

lemma base_nonneg (x y : w.S) : 0 ≤ w.base x y :=
  div_nonneg (hd _ _) (by positivity)

omit hd in
lemma base_le (x : w.S) : (∑ y : w.S, w.base x y * val w.f y) ≤ val w.f x := by
  simp only [base,div_mul_eq_mul_div,←sum_div]
  rw [div_le_iff₀ (by positivity : 0 < 1+δ),mul_comm (val w.f _)]
  have u := w.sub x x.property
  rw [row_of_finite D w.off] at u
  rw [Finset.sum_coe_sort (f := fun y => H D 1 x y * val w.f y)]
  exact u

def chain (hD : D.IsSymmetric) (hd : ∀ x y, 0 ≤ H D 1 x y) (hδ : 0 < δ) :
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
    refine add_nonneg (w.base_nonneg hd hδ _ _) ?_
    split
    · exact div_nonneg (sub_nonneg.mpr (w.base_le hδ x)) (w.pos x x.property).le
    · exact le_rfl
  · intro x y
    have t : w.base x y = w.base y x := by rw [base,base,H_symm hD]
    by_cases h : x = y
    · rw [h]
    · rw [t,if_neg h,if_neg (Ne.symm h)]
  · intro x
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
      one_mul]
    unfold r
    rw [div_mul_cancel₀ _ (w.pos x x.property).ne']
    ring

end Window
end Interval
end Counting
end RandomWalks
