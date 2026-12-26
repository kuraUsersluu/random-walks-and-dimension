import RandomWalks.RecordOrbit

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt
open ReturnTail

variable {a : Seq} {n : ℕ} (h : Moments a)
include h

lemma power_quad (hr : Record a powerProfile n) : Record a quad n := by
  refine ⟨hr.1,?_⟩
  intro k hk hkn
  have eq (i : ℕ) : c a i / quad i = c a i / powerProfile i * √i := by
    rw [quad,powerProfile,one_div,one_div,div_inv_eq_mul,div_inv_eq_mul]
    rw [mul_assoc,mul_assoc,←sq,sq_sqrt (Nat.cast_nonneg i)]
    ring
  rw [eq,eq]
  exact mul_le_mul (hr.2 k hk hkn) (sqrt_le_sqrt (Nat.cast_le.mpr hkn)) (by positivity)
    (div_nonneg (c_pos h _).le (powerProfile_pos _ hr.1).le)

omit h in
lemma clamped {N j : ℕ} {β C : ℝ}
    (hr : Recurrence (b a j) N β C) :
    Recurrence (fun i => b a j (min i N)) N β C := by
  have e (m : ℕ) : late (fun i => b a j (min i N)) m N = late (b a j) m N := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [min_eq_left (by have := (mem_Ico.mp hi).2; omega : i ≤ N)]
  have t : cumul (fun i => b a j (min i N)) N = cumul (b a j) N := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [min_eq_left (by have := mem_range.mp hi; omega : i ≤ N)]
  intro i hi hin
  rw [e,t,e]
  exact hr i hi hin

theorem pointwise_record (h0 : a 0 = 1) {N j : ℕ} (hN : 1 ≤ N) (hj : N ≤ j)
    (hjn : j ≤ n) (hn : n ≤ 16*N)
    {β C : ℝ} (hb : 0 < β) (hb' : β < 1) (hc : 0 ≤ C)
    (hr : Recurrence (b a j) N β C)
    {m : ℕ} (hm : 0 < m) (hmC : 2 * (C / (1 - √β)) ≤ √m) :
    c a n / powerProfile n ≤ 256 * (C / (1 - √β) * (2 * m)) := by
  let u := fun i => b a j (min i N)
  have hu (i : ℕ) : 0 ≤ u i := (b_pos h _ _).le
  have hm' : Antitone u := fun i l hil => b_early_mono h
    (min_le_min_right N hil) ((min_le_right _ _).trans hj)
  have hu' (i : ℕ) : u i ≤ 1 :=
    (hm' (Nat.zero_le _)).trans_eq (by simp [u,b,h0])
  have ht := pointwise hu hm' hN (fun k hk hkn =>
    late_bound hu hu' hb hb' hc (clamped hr) hm hmC hk hkn)
  have e : (n:ℝ) ≤ 16*N := by exact_mod_cast hn
  have r : √n ≤ 4*√N := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    linarith only [e]
  have y : c a n ≤ u N := b_lower h hjn _
  rw [powerProfile,one_div,div_inv_eq_mul,mul_comm (c a n)]
  exact (mul_le_mul (mul_le_mul e r (by positivity) (by positivity)) y (c_pos h n).le
    (by positivity)).trans (by linarith only [ht])

theorem power_of_recurrence (h0 : a 0 = 1)
    (hr : ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C ∧ ∀ᶠ n in atTop, Record a quad n →
      Recurrence (b a (2*(n/8))) (n/8) β C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → c a n ≤ D / ((n:ℝ)*√n) := by
  obtain ⟨β,C,hb,hb',hc,ht⟩ := hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*(C/(1-√β)))^2)
  have hp : 0 < (m:ℝ) := lt_of_le_of_lt (sq_nonneg _) hm
  have hm' : 0 < m := by exact_mod_cast hp
  let D := max ((N+8:ℕ)*√(N+8:ℕ)) (256*(C/(1-√β)*(2*m)))
  have hD : 0 ≤ D := le_trans (by positivity) (le_max_left _ _)
  have hu (n : ℕ) (hrn : Record a powerProfile n) : c a n / powerProfile n ≤ D := by
    rcases le_or_gt (N+8) n with hn | hn
    · exact (pointwise_record h h0 (by omega : 1 ≤ n/8) (by omega) (by omega) (by omega)
        hb hb' hc (hN n (by omega) (power_quad h hrn)) hm'
        (le_sqrt_of_sq_le hm.le)).trans (le_max_right _ _)
    · have e : c a n ≤ 1 := (c_antitone h (Nat.zero_le _)).trans_eq (by simp [b,c,h0])
      rw [powerProfile,one_div,div_inv_eq_mul]
      exact ((mul_le_of_le_one_left (by positivity) e).trans
        (mul_le_mul (Nat.cast_le.mpr hn.le) (sqrt_le_sqrt (Nat.cast_le.mpr hn.le))
          (by positivity) (by positivity))).trans (le_max_left _ _)
  refine ⟨D,hD,fun n hn => ?_⟩
  have t := (div_le_iff₀ (powerProfile_pos n hn)).mp (bounded_iff_records.mpr hu n hn)
  simpa only [powerProfile,mul_one_div] using t

end Tilt

namespace Counting
namespace Interval
open L2 HilbertKernel ReturnTail

variable {U : Type*} {Q : L2 U →L[ℝ] L2 U} {o : U} {B : ℝ}

theorem tilted_power (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hq : ∀ x y, 0 ≤ HilbertKernel.entry delta Q x y) (htr : Transitive delta Q o)
    (hr : ∀ x, HasSum (HilbertKernel.entry delta Q x) B) (hB : 1 < B)
    (h : Tilt.Moments (moment Q (delta o)))
    (hs : Tendsto (Tilt.d (moment Q (delta o))) atTop (𝓝 0)) :
    let a := moment Q (delta o)
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → Tilt.c a n ≤ D / ((n:ℝ)*√n) := by
  intro a
  have h0 : a 0 = 1 := by
    unfold a
    rw [moment_zero,(orthonormal U).1,one_pow]
  apply Tilt.power_of_recurrence h h0
  obtain ⟨s,b,δ₀,hsp,hb,hδ₀,hδ₁,hrows⟩ := row_constants htr hr hB
  let χ := δ₀/4
  have hχ : 0 < χ := by unfold χ; positivity
  have hχ' : χ ≤ 1 := by unfold χ; linarith
  have δp : 0 < (1+χ)^2-1 := by nlinarith
  have δu : (1+χ)^2-1 ≤ δ₀ := by unfold χ; nlinarith
  let β := exp (-b/2)
  have bp : 0 < β := exp_pos _
  have bl : β < 1 := exp_lt_one_iff.mpr (by linarith)
  have be : exp (-b) = β^2 := by unfold β; rw [sq,←exp_add,add_halves]
  let γ := s^2/2*(1-β)
  have gp : 0 < γ := mul_pos (by positivity) (sub_pos.mpr bl)
  have hq' (x y : U) : 0 ≤ H Q 1 x y := by rw [H_one]; exact hq _ _
  obtain ⟨A,M,hA,hc⟩ := eventually_clip hQ hq' h hsp hχ hχ' gp
  refine ⟨β,sharpRate A (2*B) b s M β,bp,bl,?_,?_⟩
  · have p : 0 < B := by linarith
    unfold sharpRate
    positivity
  have t : Tendsto (fun n => exp (Tilt.d a (2*(n/8)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def,exp_zero,a] using (continuous_exp.tendsto _).comp
      (hs.comp eighth_tendsto)
  filter_upwards [hc,t.eventually_lt_const
    (by norm_num : (1:ℝ) < 2)] with n hn hw hrec
  let j := 2*(n/8)
  let D := tiltOp Q (delta o) j
  have hD : ‖D‖ ≤ 2 := by
    unfold D tiltOp
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,h1,mul_one]
    exact hw.le
  obtain ⟨t,ht,he,⟨w⟩⟩ := hn hrec
  have hd (x y : U) : HilbertKernel.entry delta Q x y ≤ H D 1 x y := by
    rw [show D = tiltOp Q (delta o) j from rfl,tilt_one]
    exact le_mul_of_one_le_left (hq _ _) (one_le_exp_iff.mpr (Tilt.d_nonneg h _))
  have rows := hrows δp δu hd
  rw [add_sub_cancel] at rows
  refine w.recurrence (tilt_symm hQ o j) (fun x y => (hq x y).trans (hd x y))
    (fun i => (Tilt.b_pos h _ i).le) ?_ (tilt_diag htr j) hD hχ hb hsp
    (by linarith : 0 ≤ 2*B) hA ht ?_ rows bp bl be (le_refl γ) he
  · intro i x y
    exact (le_abs_self _).trans
      (tilted_entry hQ hp (common_diagonal (orthonormal U) expansion htr) _ _ _ _)
  · intro x T
    simp only [tilt_one,←mul_sum]
    exact mul_le_mul hw.le ((hr x).summable.sum_le_tsum T (fun y _ => hq x y)
      |>.trans_eq (hr x).tsum_eq) (sum_nonneg fun y _ => hq x y) (by norm_num)

end Interval
end Counting

end RandomWalks
