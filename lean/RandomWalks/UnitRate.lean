import RandomWalks.UnitQuarter

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open L2 ReturnTail

lemma unit_beta {b : ℝ} (hp : 0 < b) (hb : b ≤ 1) :
    let β := exp (-b/2)
    1/2 ≤ β ∧ β < 1 ∧ b/4 ≤ 1-β ∧ b/4 ≤ √(1-β) ∧ b/8 ≤ 1-√β := by
  intro β
  have hl : 1/2 ≤ β := by unfold β; linarith only [hb,add_one_le_exp (-b/2)]
  have hu : β < 1 := exp_lt_one_iff.mpr (by linarith)
  have t : b/4 ≤ 1-β := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b/2)) (exp_pos (-b/2)).le
    rw [←exp_add,show b/2 + -b/2 = 0 by ring,exp_zero] at h
    unfold β at *
    linarith only [h,mul_le_mul_of_nonneg_left hl hp.le]
  have e := sq_sqrt (exp_pos (-b/2)).le
  have l : √β < 1 := by simpa using sqrt_lt_sqrt (exp_pos (-b/2)).le hu
  refine ⟨hl,hu,t,le_sqrt_of_sq_le ?_,?_⟩
  · linarith only [t,hp,mul_le_mul_of_nonneg_left hb hp.le]
  · unfold β at *
    linarith only [t,e,sq_nonneg (1-√(exp (-b/2)))]

def unitRate (ε M s : ℝ) :=
  ε⁻¹*(10*√3+96*3+M^2) / ((s^2/2)*(1/2)*(1/4)*(1/8))

lemma unit_rate {ε M s m : ℝ} (hp : 0 < ε) (hs : 0 < s) (hm : 1 ≤ m) :
    let b := 1/m
    let β := exp (-b/2)
    sharpRate (ε/m)⁻¹ 2 b s (M*m) β / (1-√β) ≤ unitRate ε M s * m^6 := by
  intro b β
  have mp : 0 < m := by linarith
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨bl,bu,_,bs,bq⟩ := unit_beta bp ((div_le_one mp).mpr hm)
  have hu : 10*√(2+1) + 96*(2+1) + (M*m)^2 ≤ (10*√3 + 96*3 + M^2)*m^2 := by
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hm (n := 2))
      (show 0 ≤ 10*√3+96*3 by positivity)]
  have hb : 0 ≤ β := (exp_pos _).le
  have hd : (s^2/2*(1/2))*b*(b/4)*(b/8) ≤ (s^2/2*β)*b*√(1-β)*(1-√β) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bl (by positivity)) bp.le) bs (by positivity) (by positivity))
      bq (by positivity) (by positivity)
  rw [sharpRate,← div_mul_eq_div_div]
  apply le_trans _ (show ((ε/m)⁻¹*((10*√3+96*3+M^2)*m^2)) /
      ((s^2/2*(1/2))*b*(b/4)*(b/8)) ≤ unitRate ε M s*m^6 by
    unfold unitRate b
    field_simp
    exact le_rfl)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu (by positivity))
    (by positivity) hd

theorem unit_pointwise {a : Seq} (h : Tilt.Moments a) (h0 : a 0 = 1)
    {m n l : ℕ} (hm : 1 ≤ m) (hn : 8 ≤ n) (hscale : m^72 ≤ n)
    {ε M s : ℝ} (hp : 0 < ε) (hs : 0 < s) (hl : 0 < l)
    (hc : 2*unitRate ε M s ≤ √l)
    (hr : let b := 1/(m:ℝ)
          let β := exp (-b/2)
          Recurrence (Tilt.b a (2*(n/8))) (n/8) β (sharpRate (ε/m)⁻¹ 2 b s (M*m) β)) :
    Tilt.c a n / quarterProfile n ≤ 256 * (unitRate ε M s * (2*l)) := by
  let b := 1/(m:ℝ)
  let β := exp (-b/2)
  let C := sharpRate (ε/m)⁻¹ 2 b s (M*m) β
  let D := unitRate ε M s
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have bp : 0 < b := by unfold b; positivity
  have bl : β < 1 := exp_lt_one_iff.mpr (by linarith)
  have bpos : 0 < β := exp_pos _
  have hu : C/(1-√β) ≤ D*(m:ℝ)^6 := unit_rate hp hs h1
  have hu' : 2*(C/(1-√β)) ≤ √(l*m^12:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_pow,sqrt_mul (Nat.cast_nonneg _),show 12 = 6*2 by norm_num,
      pow_mul,sqrt_sq (by positivity)]
    change 2*D ≤ _ at hc
    linarith only [hu,mul_le_mul_of_nonneg_right hc (show 0 ≤ (m:ℝ)^6 by positivity)]
  have hc' : 0 ≤ C := by unfold C sharpRate; positivity
  have t := Tilt.pointwise_record h h0 (by omega : 1 ≤ n/8) (by omega)
    (by omega : 2*(n/8) ≤ n) (by omega) bpos bl hc' hr
    (by positivity : 0 < l*m^12) hu'
  apply Tilt.large_slope hscale _ h (by omega)
  apply t.trans
  rw [Nat.cast_mul,Nat.cast_pow]
  change 256*(C/(1-√β)*(2*((l:ℝ)*(m:ℝ)^12))) ≤ 256*(D*(2*l))*(m:ℝ)^18
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*((l:ℝ)*(m:ℝ)^12)))
    (by norm_num : (0:ℝ) ≤ 256)).trans_eq
  ring

end Interval
end Counting
end RandomWalks
