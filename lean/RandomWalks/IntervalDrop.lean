import RandomWalks.IntervalWindow

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2
namespace Interval
namespace Window
variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N : ℕ} {δ M B b s : ℝ}
    (w : Window D N δ M) (hD : D.IsSymmetric) (hd : ∀ x y, 0 ≤ H D 1 x y)
    (hδ : 0 < δ)

def leak : L2 U := D w.f - cut w.S (D w.f)

lemma leak_small : ‖w.leak‖ ≤ δ := by
  apply le_trans _ w.err
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2.norm_sq,L2.norm_sq]
  apply (summable_sq _).tsum_le_tsum _ (summable_sq _)
  intro x
  rw [leak,val_sub,val_sub]
  by_cases hx : x ∈ w.S
  · rw [cut_mem _ hx,sub_self]; simpa using sq_nonneg (val (D w.f) x - val w.f x)
  · rw [cut_out _ _ _ hx,w.off _ hx]

include hd in
lemma leak_nonneg (x : U) : 0 ≤ val w.leak x :=
  sub_nonneg.mpr (cut_le w.S (action_nonneg hd w.nonneg_f) x)

include hd hD hδ

lemma base_le_chain (x y : w.S) :
    w.base x y ≤ (w.chain hD hd hδ).Q x y := by
  classical
  change w.base x y ≤ w.base x y + _
  apply le_add_of_nonneg_right
  split
  · exact div_nonneg (sub_nonneg.mpr (w.base_le hδ x)) (w.pos x x.property).le
  · exact le_rfl

lemma chain_bound (hr : ∀ x (T : Finset U), ∑ y ∈ T, H D 1 x y ≤ B) (x : w.S) :
    ∑ y, (w.chain hD hd hδ).Q x y ≤ B+1 := by
  classical
  let r := fun x : w.S => (val w.f x - ∑ y : w.S, w.base x y * val w.f y) / val w.f x
  change ∑ y : w.S, (w.base x y + if x = y then r x else 0) ≤ B+1
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ x)]
  apply add_le_add
  · apply le_trans (b := ∑ y : w.S, H D 1 x y)
    · exact sum_le_sum fun y _ => div_le_self (hd _ _) (by linarith)
    · rw [Finset.sum_coe_sort (f := fun y => H D 1 x y)]
      exact hr x w.S
  · exact (div_le_one (w.pos x x.property)).mpr
      (sub_le_self _ (sum_nonneg fun y _ => mul_nonneg (w.base_nonneg hd hδ _ _) (w.pos y y.property).le))

/-- Either a downward step occurs with definite probability, or a
heavy edge into the omitted set is detected by one more application
of D to the leakage vector. -/
lemma drop_point (hs : 0 < s) (x : w.S)
    (h : ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+δ)) ∧
      exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+δ)) :
    let c := w.chain hD hd hδ
    s^2 * val w.f x ^ 2 ≤
      val w.f x ^ 2 * (∑ y, c.K x y * c.first b x y) + val w.f x * val (D w.leak) x := by
  classical
  let c := w.chain hD hd hδ
  obtain ⟨T,ht,hu⟩ := h
  have vp := (w.pos x x.property).le
  by_cases hT : T ⊆ w.S
  · have heavy : exp (2*b) ≤ ∑ y with s ≤ c.Q x y, c.Q x y := by
      let e : w.S ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
      let A := univ.filter (fun y => s ≤ c.Q x y)
      apply hu.trans
      apply le_trans (b := ∑ y ∈ A.map e, H D 1 x y / (1+δ))
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => div_nonneg (hd _ _) (by positivity))
        intro y hy
        let z : w.S := ⟨y,hT hy⟩
        exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,
          (ht y hy).trans (w.base_le_chain hD hd hδ x z)⟩,rfl⟩
      · rw [sum_map]
        exact sum_le_sum fun y _ => w.base_le_chain hD hd hδ x y
    obtain ⟨y,hy,he⟩ := c.heavy_drop hs x heavy
    have hh : s^2 ≤ c.K x y * c.first b x y := by
      rw [Compression.first,if_pos he,mul_one]
      exact c.K_large hs hy
    have t := hh.trans (single_le_sum (s := univ) (f := fun z => c.K x z*c.first b x z)
      (fun z _ => mul_nonneg (c.K_nonneg x z) (c.first_nonneg b x z)) (mem_univ y))
    rw [mul_comm (s^2)]
    exact (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg vp (action_nonneg hd (w.leak_nonneg hd) _)))
  · obtain ⟨y,hy,hy'⟩ := not_subset.mp hT
    have e := (ht y hy).trans (div_le_self (hd _ _) (by linarith))
    have d : s*val w.f x ≤ val w.leak y := by
      rw [leak,val_sub,cut_out _ _ _ hy',sub_zero]
      rw [H_symm hD] at e
      exact (mul_le_mul_of_nonneg_right e vp).trans (row_point hd w.nonneg_f _ _)
    have t := (mul_le_mul e d (mul_nonneg hs.le vp) (hd _ _)).trans
      (row_point hd (w.leak_nonneg hd) _ _)
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun z _ => mul_nonneg (c.K_nonneg x z) (c.first_nonneg b x z))))
    linarith only [mul_le_mul_of_nonneg_left t vp]

theorem drop_mass (hs : 0 < s) (hN : ‖D‖ ≤ 2) (hsmall : 4*δ ≤ s^2)
    (hh : ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+δ)) ∧
      exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+δ)) :
    s^2/2 ≤ (w.chain hD hd hδ).mass b := by
  have t := sum_le_sum (s := univ) (fun x _ => w.drop_point hD hd hδ hs x (hh x))
  rw [sum_add_distrib,←mul_sum,w.finite_norm,mul_one] at t
  have u : (∑ x : w.S, val w.f x * val (D w.leak) x) ≤ 2*δ := by
    rw [Finset.sum_coe_sort (f := fun x => val w.f x * val (D w.leak) x), ←inner_of_finite w.off]
    refine (real_inner_le_norm _ _).trans ?_
    rw [w.unit,one_mul]
    exact (D.le_opNorm _).trans (mul_le_mul hN w.leak_small (norm_nonneg _) (by norm_num))
  let c := w.chain hD hd hδ
  change s^2/2 ≤ ∑ x : w.S, val w.f x ^ 2 * ∑ y, c.K x y * c.first b x y
  linarith only [t,u,hsmall]

end Window
end Interval
end Counting
end RandomWalks
