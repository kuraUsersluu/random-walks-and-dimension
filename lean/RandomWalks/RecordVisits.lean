import RandomWalks.RecordLoss

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2
namespace Interval
open ReturnTail

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N L j : ℕ} {t A χ γ b : ℝ} {a : Seq}

namespace Clip
variable (w : Clip D N t A χ γ)
    (hd : ∀ x y, 0 ≤ H D 1 x y) (ha : ∀ i, 0 ≤ a i)
    (hbound : ∀ i x y, H D i x y ≤ a i)

include hd in
lemma cost_nonneg (z x : U) (I : Finset ℕ) :
    0 ≤ val (cost D w.g z I) x := by
  rw [cost_at]
  exact mul_nonneg (w.nonneg_g _) (sum_nonneg fun i _ => H_nonneg hd i _ _)

include hd ha hbound

/-- First-hit estimate. At the target use the diagonal bound, and
away from the target advance one step with the remaining endpoint. -/
lemma total_cost {n : ℕ} (hn : n ≤ N) (z x : U) :
    val (cost D w.g z (range (n+1))) x ≤ cumul a N * val ((D^n) w.F) x := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x = z
    · subst x
      rw [cost_at,mul_comm]
      have t : (∑ i ∈ range (0+1), H D i z z) ≤ cumul a N :=
        (sum_le_sum fun i _ => hbound i z z).trans (cumul_mono ha hn)
      exact mul_le_mul t (w.dom _ hn z) (w.nonneg_g _) (cumul_nonneg ha N)
    · rw [cost_at,sum_range_one,H,HilbertKernel.entry,pow_zero,ContinuousLinearMap.one_apply,
        orthonormal_iff_ite.mp (orthonormal U),if_neg hx,mul_zero]
      exact mul_nonneg (cumul_nonneg ha N) (w.nonneg x)
  | succ n ih =>
    by_cases hx : x = z
    · subst x
      rw [cost_at,mul_comm]
      have t : (∑ i ∈ range (n+1+1), H D i z z) ≤ cumul a N :=
        (sum_le_sum fun i _ => hbound i z z).trans (cumul_mono ha hn)
      exact mul_le_mul t (w.dom _ hn z) (w.nonneg_g _) (cumul_nonneg ha N)
    · have t := action_mono hd (u := cost D w.g z (range (n+1)))
        (v := cumul a N • (D^n) w.F) (fun y => ih (by omega) y) x
      rw [map_smul,smul_apply] at t
      rw [cost_succ,add_apply,smul_apply,← inner_delta (delta z) x,
        orthonormal_iff_ite.mp (orthonormal U),if_neg hx,mul_zero,add_zero,
        pow_succ' D,ContinuousLinearMap.mul_apply]
      exact t

theorem cost_bound (z x : U) :
    val (cost D w.g z (shifted L N j)) x ≤ cumul a N * val ((D^(N-j)) w.F) x := by
  apply le_trans _ (w.total_cost hd ha hbound (Nat.sub_le N j) z x)
  rw [cost_at,cost_at]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => H_nonneg hd i _ _)) (w.nonneg_g _)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  rw [mem_Ico] at hk
  rw [mem_range]
  omega


def count (L j : ℕ) (x z : w.S) : ℝ :=
  val (cost D w.g z (shifted L N j)) x / val w.f x

def shortfall (x : w.S) : ℝ := val (w.f-w.g) x / val w.f x

omit hd ha hbound in
lemma shortfall_nonneg (x : w.S) : 0 ≤ w.shortfall x :=
  div_nonneg (sub_nonneg.mpr (w.le _)) (w.pos _ x.property).le

omit hd ha hbound in
lemma shortfall_bound :
    ∑ x : w.S, val w.f x^2 * w.shortfall x ≤ γ := by
  have e (x : w.S) : val w.f x^2 * w.shortfall x = val w.f x * val (w.f-w.g) x := by
    have hx := w.pos _ x.property
    rw [shortfall]
    field_simp
  simp_rw [e]
  rw [sum_coe_sort (f := fun x => val w.f x * val (w.f-w.g) x)]
  have eq : (∑ x ∈ w.S, val w.f x * val (w.f-w.g) x) = ⟪cut w.S w.f,w.f-w.g⟫ := by
    rw [inner_of_finite (cut_out _ _)]
    exact sum_congr rfl fun x hx => by rw [cut_mem _ hx]
  rw [eq]
  exact (real_inner_le_norm _ _).trans (by rw [w.unit,one_mul]; exact w.close)

omit hd ha hbound in
theorem count_self (hdiag : ∀ i x, H D i x x = a i) (L : ℕ) (x : w.S) :
    late a L N - late a L N*w.shortfall x ≤ w.count L 0 x x := by
  rw [count,cost_at,shifted,sum_image (shift_inj (Nat.zero_le L)),shortfall,val_sub]
  simp only [Nat.sub_zero,hdiag,late]
  have hp := w.pos _ x.property
  field_simp
  exact le_of_eq (by ring)

variable (hD : D.IsSymmetric)

include hD

theorem count_above (hj : j ≤ L) {l : ℕ} (ht : l ≤ L-j) (x z : w.S)
    (hu : (w.chain hD hd).height z + b ≤ (w.chain hD hd).height x) :
    w.count L j x z ≤ exp (-b)*late a l N := by
  have h : val w.g z ≤ exp (-b)*val w.f x :=
    (w.le _).trans ((w.chain hD hd).distance_discount hu)
  rw [count,cost_at,shifted,sum_image (shift_inj hj),div_le_iff₀ (w.pos x x.property)]
  have k := (sum_le_sum (s := Ico L (N+1)) (fun i _ => hbound (i-j) x z)).trans
    (Compression.shift_bound a ha hj ht N)
  exact (mul_le_mul h k (sum_nonneg (fun _ _ => H_nonneg hd _ _ _))
    (mul_nonneg (exp_pos _).le (w.pos x x.property).le)).trans_eq (by ring)

omit hD in
theorem cost_upper (z x : U) :
    val (cost D w.g z (shifted L N j)) x ≤ (cumul a N*A) * val w.f x := by
  exact (w.cost_bound hd ha hbound z x).trans
    ((mul_le_mul_of_nonneg_left (w.upper _ (Nat.sub_le N j) x) (cumul_nonneg ha N)).trans_eq
      (mul_assoc _ _ _).symm)

omit hD in
theorem count_final (j : ℕ) (x z : w.S) : w.count L j x z ≤ cumul a N*A :=
  (div_le_iff₀ (w.pos _ x.property)).mpr (w.cost_upper hd ha hbound z x)

theorem count_step (hj : j < L) (x z : w.S) :
    w.count L j x z ≤ (∑ y, (w.chain hD hd).K x y * w.count L (j+1) y z) +
      (cumul a N*A)*w.rel x := by
  let c := w.chain hD hd
  let v := cost D w.g z (shifted L N (j+1))
  have h := w.loss_dom hd x (u := v) (v := w.f)
    (fun y => w.cost_upper (L := L) (j := j+1) hd ha hbound z y)
  have s : ∑ y : w.S, w.base x y*val v y ≤
      (∑ y : w.S, c.K x y * w.count L (j+1) y z) * val w.f x := by
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    have hx : 0 < c.f x := c.pos _
    have hy : 0 < c.f y := c.pos _
    refine (mul_le_mul_of_nonneg_right (w.base_le_chain hD hd x y)
      (show 0 ≤ val v y from w.cost_nonneg hd z y _)).trans_eq ?_
    change c.Q x y * val v y = c.K x y * (val v y / c.f y) * c.f x
    rw [Compression.K,show c.lam = 1 from rfl]
    field_simp
  rw [count,cost_step _ _ _ hj,div_le_iff₀ (w.pos x x.property),add_mul,rel,
    mul_assoc,div_mul_cancel₀ _ (w.pos x x.property).ne']
  change val (D v) x ≤ (∑ y : w.S, c.K x y * w.count L (j+1) y z) * val w.f x + _
  rw [loss] at h
  linarith only [h,s]

end Clip
end Interval
end Counting
end RandomWalks
