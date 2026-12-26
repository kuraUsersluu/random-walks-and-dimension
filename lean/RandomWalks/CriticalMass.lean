import RandomWalks.Critical

open Finset Filter
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Renewal

variable {p f : Seq} (h : Renewal p f)

include h in
theorem critical_mass (hp : Summable p) :
    0 < 1 / (∑' n, p n) ∧ HasSum f (1 - 1 / (∑' n, p n)) := by
  have hf := Summable.of_nonneg_of_le h.f_nonneg h.first_le hp
  have u := h.green_identity hf.hasSum hp.hasSum
  have h0 := (zero_lt_one.trans_le ((h.green_ge_one 0).trans (cumul_le h.p_nonneg hp.hasSum 0)))
  have t := (eq_div_iff h0.ne').mpr ((mul_comm _ _).trans u)
  refine ⟨one_div_pos.mpr h0, ?_⟩
  rw [← t, sub_sub_cancel]
  exact hf.hasSum

/-- Interpolate the exponential weight with the weight at one. -/
theorem power_chord {z b : ℝ} (hz : 1 ≤ z) (hb : 0 < b) (hb' : b ≤ 1) (n : ℕ) :
    (1+b*(z-1))^n ≤ 1 + b*(z^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have t := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+b*(z-1) from
      add_nonneg zero_le_one (mul_nonneg hb.le (sub_nonneg.mpr hz)))
    have u := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hb'))
      (mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (one_le_pow₀ hz (n := n))))
    linarith only [t,u]

include h in
theorem first_radius (hp : Summable p)
    (hr : ∀ z : ℝ, 1 < z → ¬ Summable (reweight z p))
    (z : ℝ) (hz : 1 < z) : ¬ Summable (reweight z f) := by
  intro hs
  obtain ⟨h0,hf⟩ := h.critical_mass hp
  let G := ∑' n, p n
  let F := ∑' n, reweight z f n
  have f0 : 0 ≤ F := tsum_nonneg (h.reweighted (zero_lt_one.trans hz).le).f_nonneg
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min zero_lt_one (div_pos h0
    (show 0 < F+1 by linarith)))
  have b1 := (lt_min_iff.mp hb').1
  have b3 : b * (F+1) < 1/G := (lt_div_iff₀ (by linarith : 0 < F+1)).mp (lt_min_iff.mp hb').2
  let y := 1+b*(z-1)
  have hy : 1 < y := lt_add_of_pos_right 1 (mul_pos hb (sub_pos.mpr hz))
  have ht (n : ℕ) : reweight y f n ≤ f n + b * reweight z f n := by
    have t := mul_le_mul_of_nonneg_left (power_chord hz.le hb b1.le n) (h.f_nonneg n)
    unfold reweight y
    linarith only [t,mul_nonneg hb.le (h.f_nonneg n)]
  have hu := h.reweighted (zero_lt_one.trans hy).le
  have H := (hf.add (hs.hasSum.mul_left b))
  have S := Summable.of_nonneg_of_le hu.f_nonneg ht H.summable
  apply hr y hy
  apply hu.summable_of_escape S.hasSum
  apply lt_of_le_of_lt (S.tsum_le_tsum ht H.summable)
  rw [H.tsum_eq]
  change 1-1/G + b*F < 1
  linarith only [b3,hb]

end Renewal
end RandomWalks
