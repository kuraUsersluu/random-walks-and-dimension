import RandomWalks.RecordVisits

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2 ReturnTail

def sharpRate (A B b s M β : ℝ) : ℝ :=
  A*(10*√(B+1) + 96*(B+1) + M^2) / ((s^2/2*β)*b*√(1-β))

namespace Clip

variable {U : Type*} {D : L2 U →L[ℝ] L2 U} {N L k : ℕ} {t A χ γ b s M B β : ℝ}
    {a : Seq} (w : Clip D N t A χ γ)
    (hD : D.IsSymmetric) (hd : ∀ x y, 0 ≤ H D 1 x y)
    (ha : ∀ i, 0 ≤ a i) (hbound : ∀ i x y, H D i x y ≤ a i)
    (hdiag : ∀ i x, H D i x x = a i)
    (hn : ‖D‖ ≤ 2) (hχ : 0 < χ) (hb : 0 < b) (hs : 0 < s) (hB : 0 ≤ B)
    (hA : 0 < A) (hsmall : 8*t ≤ s^2)
    (hr : ∀ x (T : Finset U), ∑ y ∈ T, H D 1 x y ≤ B)
    (hh : ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+χ)^2) ∧
      exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+χ)^2)
    (hβ : 0 < β) (hβ' : β < 1) (he : exp (-b) = β^2)
    (hγ : γ ≤ s^2/2 * (1-β)) (ht : (N+1:ℕ)*(6*t) ≤ M)

include w hD hd ha hbound hdiag hn hχ hb hs hB hA hsmall hr hh hβ hβ' he hγ ht

theorem weighted_late (hk : k < L) (hL : L ≤ N) :
    (s^2/2*β)*(late a L N - β*late a (L-k) N) ≤
      cumul a N * A * ((10*√(B+1) + 96*(B+1) + M^2) / (b*√(k+1:ℕ))) := by
  let c := w.chain hD hd
  let C := exp (-b)*late a (L-k) N
  have hC : 0 ≤ C := mul_nonneg (exp_pos _).le (late_nonneg ha _ _)
  have hu := cumul_nonneg ha N
  have hm : ((k+1:ℕ):ℝ)^2 * (∑ x, c.f x^2 * (w.rel x)^2) ≤ M^2 := by
    have tp : 0 ≤ t := (norm_nonneg _).trans w.err
    have t0 := (mul_le_mul_of_nonneg_right
      (show ((k+1:ℕ):ℝ) ≤ (N+1:ℕ) by exact_mod_cast (show k+1 ≤ N+1 by omega))
      (show 0 ≤ 6*t by positivity)).trans ht
    apply (mul_le_mul_of_nonneg_left (w.rel_square hd hn) (sq_nonneg ((k+1:ℕ):ℝ))).trans
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) t0 2
  have u := c.weighted_stop (s := k) (W := w.count L) hb
    (by linarith : 0 ≤ B+1) (w.chain_bound hD hd hr) (w.rel_nonneg hd) hm hC
    (mul_nonneg hu hA.le) (fun _ hi => w.count_step hd ha hbound hD (hi.trans hk))
    (fun _ hi => w.count_above hd ha hbound hD (hi.trans hk.le) (by omega))
    (w.count_final hd ha hbound k)
  have t0 := (c.weighted_initial (W := w.count L) (b := b) (C := C)
    (late_nonneg ha L N) w.shortfall w.shortfall_nonneg w.shortfall_bound
    (w.count_self hdiag L)).trans u
  have hpos := w.drop_mass hD hd hχ hs hn hsmall hh
  have e : c.mass b * β ≤ c.mass b - γ := by
    linarith only [hγ,mul_le_mul_of_nonneg_right hpos (sub_nonneg.mpr hβ'.le)]
  by_cases h : 0 ≤ late a L N - β * late a (L-k) N
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpos hβ.le) h).trans
    unfold C at t0
    rw [he] at t0
    linarith only [t0,mul_le_mul_of_nonneg_right e (late_nonneg ha L N)]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans
      (by positivity)

theorem recurrence : Recurrence a N β (sharpRate A B b s M β) := by
  intro L hL hN
  let i := ⌈β*L⌉₊
  let k := L-i
  have hi : 0 < i := Nat.ceil_pos.mpr (by positivity)
  have hil : i ≤ L := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hβ'.le)
  have hk : k < L := by omega
  have hx : (1-β)*L ≤ ((k+1 : ℕ) : ℝ) := by
    have hle := Nat.ceil_lt_add_one (by positivity : 0 ≤ β * L)
    unfold k i
    rw [Nat.cast_succ,Nat.cast_sub hil]
    linarith only [hle]
  have hx' := sqrt_le_sqrt hx
  rw [sqrt_mul (sub_nonneg.mpr hβ'.le)] at hx'
  have u := w.weighted_late hD hd ha hbound hdiag hn hχ hb hs hB hA hsmall hr hh hβ hβ'
    he hγ ht hk hN
  rw [show L-k = i by omega] at u
  rw [← sub_le_iff_le_add]
  have hu := cumul_nonneg ha N
  have hz := sub_pos.mpr hβ'
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < s^2/2*β)).mp
  refine u.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by positivity) (by positivity : 0 < b*(√(1-β)*√L)) (mul_le_mul_of_nonneg_left hx' hb.le))
    (mul_nonneg hu hA.le)).trans_eq ?_)
  unfold sharpRate
  field_simp

end Clip

end Interval
end Counting
end RandomWalks
