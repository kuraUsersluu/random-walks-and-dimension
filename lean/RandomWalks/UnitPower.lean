import RandomWalks.UnitOrbit

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2 HilbertKernel ReturnTail

variable {U : Type*} {Q : L2 U →L[ℝ] L2 U} {o : U} {s C : ℝ}

theorem unit_power (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hq : ∀ x y, 0 ≤ HilbertKernel.entry delta Q x y) (htr : Transitive delta Q o)
    (hr : ∀ x, HasSum (HilbertKernel.entry delta Q x) 1)
    (h : Tilt.Moments (moment Q (delta o)))
    (hs : Tendsto (Tilt.d (moment Q (delta o))) atTop (𝓝 0))
    (hsp : 0 < s)
    (hrow : ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ HilbertKernel.entry delta Q x y) ∧
      ∑ y ∈ T, HilbertKernel.entry delta Q x y = 1)
    (hC : 0 ≤ C) (ha : ∀ n : ℕ, 1 ≤ n → moment Q (delta o) n ≤ C / (n:ℝ)^90) :
    let a := moment Q (delta o)
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → Tilt.c a n ≤ D / ((n:ℝ)*quarter n) := by
  intro a
  have h0 : a 0 = 1 := by
    unfold a
    rw [moment_zero,(orthonormal U).1,one_pow]
  have hq' (x y : U) : 0 ≤ H Q 1 x y := by rw [H_one]; exact hq _ _
  obtain ⟨ε,M,ep,hc⟩ := unit_clip hQ hq' h hsp
  obtain ⟨l,hl⟩ := exists_nat_gt ((2*unitRate ε M s)^2)
  have lp : 0 < (l:ℝ) := lt_of_le_of_lt (sq_nonneg _) hl
  have lp' : 0 < l := by exact_mod_cast lp
  have t : Tendsto (fun n => exp (Tilt.d a (2*(n/8)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,exp_zero,a] using (continuous_exp.tendsto _).comp
      (hs.comp eighth_tendsto)
  let R := max (C*exp 4*2^90) (256*(unitRate ε M s*(2*l)))
  have ev : ∀ᶠ n in atTop, Tilt.Record a quarterProfile n →
      Tilt.c a n / quarterProfile n ≤ R := by
    filter_upwards [hc,t.eventually_lt_const (by norm_num : (1:ℝ) < 2),
      eventually_ge_atTop 8] with n hv hw hn hrec
    obtain ⟨m,hm,hlo,hhi⟩ := Tilt.integer_scale (by omega : 1 ≤ n)
    let j := 2*(n/8)
    rcases le_or_gt (Tilt.d a j) (4/(m:ℝ)) with hsmall | hlarge
    · exact (Tilt.small_slope hC ha hm hhi (by unfold j; omega) hsmall h).trans
        (le_max_left _ _)
    let D := tiltOp Q (delta o) j
    have hD : ‖D‖ ≤ 2 := by
      unfold D tiltOp
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,h1,mul_one]
      exact hw.le
    obtain ⟨t,ht,he,⟨w⟩⟩ := hv (Tilt.quarter_quad h hrec) m hm hlo
    let b := 1/(m:ℝ)
    let β := exp (-b/2)
    have bp : 0 < b := by unfold b; positivity
    have hβ : 0 < β := exp_pos _
    have hβ' : β < 1 := exp_lt_one_iff.mpr (by linarith)
    have eb : exp (-b) = β^2 := by unfold β; rw [sq,←exp_add,add_halves]
    have hb : 4*b ≤ Tilt.d a j := by unfold b; rw [mul_one_div]; exact hlarge.le
    have rows := unit_rows hsp hrow bp hb
    have hg (x y : U) : 0 ≤ H D 1 x y := by
      rw [show D = tiltOp Q (delta o) j from rfl,tilt_one]
      exact mul_nonneg (exp_pos _).le (hq _ _)
    apply le_trans _ (le_max_right _ _)
    apply unit_pointwise h h0 hm hn hlo ep hsp lp' (le_sqrt_of_sq_le hl.le)
    refine w.recurrence (tilt_symm hQ o j) hg (fun i => (Tilt.b_pos h _ i).le) ?_
      (tilt_diag htr j) hD bp bp hsp (by norm_num) (by positivity) ht ?_ rows
      hβ hβ' eb le_rfl he
    · intro i x y
      exact (le_abs_self _).trans
        (tilted_entry hQ hp (common_diagonal (orthonormal U) expansion htr) _ _ _ _)
    · intro x T
      simp only [tilt_one,←mul_sum]
      have hx := ((hr x).summable.sum_le_tsum T (fun y _ => hq x y)).trans_eq (hr x).tsum_eq
      exact (mul_le_mul hw.le hx (sum_nonneg fun y _ => hq x y)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  let L := max (N*quarter N) R
  have z (n : ℕ) (hn : Tilt.Record a quarterProfile n) : Tilt.c a n / quarterProfile n ≤ L := by
    rcases le_or_gt N n with hu | hu
    · exact (hN n hu hn).trans (le_max_right _ _)
    · have ec : Tilt.c a n ≤ 1 :=
        (Tilt.c_antitone h (Nat.zero_le _)).trans_eq (by simp [Tilt.b,Tilt.c]; exact h0)
      rw [quarterProfile,one_div,div_inv_eq_mul]
      exact ((mul_le_of_le_one_left (by unfold quarter; positivity) ec).trans
        (mul_le_mul (Nat.cast_le.mpr hu.le) (quarter_mono (Nat.cast_le.mpr hu.le))
          (by unfold quarter; positivity) (by positivity))).trans (le_max_left _ _)
  refine ⟨L,le_trans (by unfold quarter; positivity) (le_max_left _ _),fun n hn => ?_⟩
  have ht := (div_le_iff₀ (quarterProfile_pos n hn)).mp (Tilt.bounded_iff_records.mpr z n hn)
  simpa only [quarterProfile,mul_one_div] using ht

end Interval
end Counting
end RandomWalks
