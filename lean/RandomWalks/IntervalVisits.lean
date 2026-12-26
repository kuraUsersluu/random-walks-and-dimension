import RandomWalks.IntervalLoss

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2
namespace Interval
namespace Window
open ReturnTail

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N L j : ℕ} {δ M b : ℝ} {a : Seq}
    (w : Window D N δ M) (hD : D.IsSymmetric) (hd : ∀ x y, 0 ≤ H D 1 x y)
    (hδ : 0 < δ) (ha : ∀ i, 0 ≤ a i) (hbound : ∀ i x y, H D i x y ≤ a i)

def count (L j : ℕ) (x z : w.S) : ℝ :=
  val (cost D w.f z (shifted L N j)) x / val w.f x

theorem count_self (hdiag : ∀ i x, H D i x x = a i) (L : ℕ) (x : w.S) :
    w.count L 0 x x = late a L N := by
  rw [count,cost_at,shifted,sum_image (shift_inj (Nat.zero_le L)),
    mul_div_cancel_left₀ _ (w.pos x x.property).ne']
  simp only [Nat.sub_zero,hdiag,late]

include hD hd hδ ha hbound

theorem count_above (hj : j ≤ L) {t : ℕ} (ht : t ≤ L-j) (x z : w.S)
    (hu : (w.chain hD hd hδ).height z + b ≤ (w.chain hD hd hδ).height x) :
    w.count L j x z ≤ exp (-b)*late a t N := by
  have h : val w.f z ≤ exp (-b)*val w.f x := (w.chain hD hd hδ).distance_discount hu
  rw [count,cost_at,shifted,sum_image (shift_inj hj),div_le_iff₀ (w.pos x x.property)]
  have k := (sum_le_sum (s := Ico L (N+1)) (fun i _ => hbound (i-j) x z)).trans
    (Compression.shift_bound a ha hj ht N)
  exact (mul_le_mul h k (sum_nonneg (fun _ _ => H_nonneg hd _ _ _))
    (mul_nonneg (exp_pos _).le (w.pos x x.property).le)).trans_eq (by ring)

omit hD hδ in
theorem count_final (j : ℕ) :
    ∃ v : w.S → ℝ, (∑ x : w.S, val w.f x^2 * (v x)^2 ≤ M^2) ∧
      ∀ x z, w.count L j x z ≤ cumul a N * v x := by
  let G := (D^(N-j)) w.F
  refine ⟨fun x => val G x / val w.f x,?_,?_⟩
  · have e (x : w.S) : val w.f x^2 * (val G x / val w.f x)^2 = val G x^2 := by
      rw [←mul_pow,mul_div_cancel₀ _ (w.pos x x.property).ne']
    simp_rw [e]
    rw [Finset.sum_coe_sort (f := fun x => val G x ^ 2)]
    exact (square_sum G w.S).trans (pow_le_pow_left₀ (norm_nonneg G)
      (w.bd _ (Nat.sub_le N j)) 2)
  · intro x z
    rw [count, ←mul_div_assoc]
    exact div_le_div_of_nonneg_right (w.cost_bound hd ha hbound z x) (w.pos x x.property).le

/-- In expectation the one-step discrepancy costs at most 3δM times
the whole diagonal sum, independently of the length of the window. -/
theorem count_step (hj : j < L) :
    let c := w.chain hD hd hδ
    ∃ r : w.S → ℝ, (∀ x, 0 ≤ r x) ∧ (∑ x, c.f x ^ 2 * r x ≤ cumul a N*(3*δ*M)) ∧
      ∀ x z, w.count L j x z ≤ (∑ y, c.K x y * w.count L (j+1) y z) + r x := by
  let c := w.chain hD hd hδ
  let G := (D^(N-(j+1))) w.F
  have hs := cumul_nonneg ha N
  refine ⟨fun x => (cumul a N*w.loss x G)/val w.f x,?_,?_,?_⟩
  · intro x
    exact div_nonneg (mul_nonneg hs (w.loss_nonneg hd hδ x
      (power_nonneg hd w.nonneg _))) (w.pos x x.property).le
  · have t := w.mean_bound hδ hD (u := G) (w.bd _ (Nat.sub_le N (j+1)))
    apply le_trans _ (mul_le_mul_of_nonneg_left t hs)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have fp := w.pos x x.property
    change val w.f x ^ 2 * _ ≤ _
    field_simp
    exact le_rfl
  · intro x z
    let v := cost D w.f z (shifted L N (j+1))
    have t := w.loss_dom hd hδ x (u := v) (v := G)
      (A := cumul a N) (fun y => w.cost_bound hd ha hbound z y)
    have s : ∑ y : w.S, w.base x y*val v y ≤
        (∑ y : w.S, c.K x y * w.count L (j+1) y z) * val w.f x := by
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      have hx : 0 < c.f x := c.pos _
      have hy : 0 < c.f y := c.pos _
      refine (mul_le_mul_of_nonneg_right (w.base_le_chain hD hd hδ x y)
        (show 0 ≤ val v y from w.cost_nonneg hd z y _)).trans_eq ?_
      change c.Q x y * val v y = c.K x y * (val v y / c.f y) * c.f x
      rw [Compression.K,show c.lam = 1 from rfl]
      field_simp
    rw [count,cost_step _ _ _ hj,div_le_iff₀ (w.pos x x.property),add_mul,
      div_mul_cancel₀ _ (w.pos x x.property).ne']
    change val (D v) x ≤ (∑ y : w.S, c.K x y * w.count L (j+1) y z) * val w.f x + _
    rw [loss] at t
    linarith only [t,s]

include w

theorem late_estimate {s B A : ℝ} {k : ℕ} (hk : k < L)
    (hb : 0 < b) (hs : 0 < s) (hB : 0 ≤ B) (hA : 0 < A)
    (hdiag : ∀ i x, H D i x x = a i)
    (hN : ‖D‖ ≤ 2) (hsmall : 4*δ ≤ s^2)
    (hr : ∀ x (T : Finset U), ∑ y ∈ T, H D 1 x y ≤ B)
    (hh : ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+δ)) ∧
      exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+δ)) :
    s^2/2 * (late a L N - exp (-b)*late a (L-k) N) ≤
      cumul a N*(3*k*δ*M + A*(10*√(B+1)/(b*√(k+1:ℕ))) + M^2/A) := by
  let c := w.chain hD hd hδ
  let C := exp (-b)*late a (L-k) N
  have t := c.stopped_sum (s := k) (b := b) (C := C) (W := w.count L)
    (fun i hi => w.count_step hD hd hδ ha hbound (hi.trans hk))
    (fun i hi => w.count_above hD hd hδ ha hbound (hi.trans hk.le) (by omega))
  rw [Compression.stopped_initial c (w.count_self hdiag L)] at t
  obtain ⟨v,hv,ht⟩ := w.count_final (L := L) hd ha hbound k
  have hC : 0 ≤ C := mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => ha i)
  have hu := cumul_nonneg ha N
  have u := c.stopped_final (W := w.count L) (by linarith : 0 ≤ B+1) hb hC hu
    (w.chain_bound hD hd hδ hr) hA v hv ht
  by_cases he : 0 ≤ late a L N - C
  · apply (mul_le_mul_of_nonneg_right (w.drop_mass hD hd hδ hs hN hsmall hh) he).trans
    linarith only [t,u]
  · have hm : 0 ≤ M := (norm_nonneg _).trans (w.bd 0 (Nat.zero_le _))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge he)).trans
      (by positivity)

end Window
end Interval
end Counting
end RandomWalks
