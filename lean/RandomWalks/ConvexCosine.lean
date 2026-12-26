import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Real Set
open scoped Real Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The cosine coefficient of a convex function over one or more full periods.
On each period, pair the two outer quarters with the reflected inner quarters. -/

private lemma pair_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc 0 1) f)
    {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (had : a < d) (hab : a ≤ b) (hbd : b ≤ d) (he : a+d = b+c) :
    f b + f c ≤ f a + f d := by
  have h : 0 < d - a := sub_pos.mpr had
  have h₁ := div_nonneg (sub_nonneg.mpr hbd) h.le
  have h₂ := div_nonneg (sub_nonneg.mpr hab) h.le
  have h₃ : (d-b)/(d-a) + (b-a)/(d-a) = 1 := by field_simp; ring
  have h₄ := hf.2 ha hd h₁ h₂ h₃
  have h₅ := hf.2 hd ha h₁ h₂ h₃
  simp only [smul_eq_mul] at h₄ h₅
  rw [show (d-b)/(d-a)*a + (b-a)/(d-a)*d = b by field_simp; ring] at h₄
  rw [show (d-b)/(d-a)*d + (b-a)/(d-a)*a = c by
    rw [show c = a+d-b by linarith]
    field_simp
    ring] at h₅
  refine (add_le_add h₄ h₅).trans_eq ?_
  field_simp
  ring

open intervalIntegral in
private lemma four_quarters (g : ℝ → ℝ) (hg : Continuous g) (a h : ℝ) :
    (∫ x in a..a+4*h, g x) = ∫ x in (0:ℝ)..h,
      (g (a+x) + g (a+2*h-x)) + (g (a+2*h+x) + g (a+4*h-x)) := by
  have h₁ := (hg.comp (show Continuous (fun x : ℝ => a+x) by fun_prop)).intervalIntegrable
    (μ := volume) 0 h
  have h₂ := (hg.comp (show Continuous (fun x : ℝ => a+2*h-x) by fun_prop)).intervalIntegrable
    (μ := volume) 0 h
  have h₃ := (hg.comp (show Continuous (fun x : ℝ => a+2*h+x) by fun_prop)).intervalIntegrable
    (μ := volume) 0 h
  have h₄ := (hg.comp (show Continuous (fun x : ℝ => a+4*h-x) by fun_prop)).intervalIntegrable
    (μ := volume) 0 h
  simp only [Function.comp_def] at h₁ h₂ h₃ h₄
  rw [integral_add (h₁.add h₂) (h₃.add h₄), integral_add h₁ h₂, integral_add h₃ h₄,
    integral_comp_add_left g, integral_comp_sub_left g, integral_comp_add_left g,
    integral_comp_sub_left g, add_zero, add_zero, sub_zero, sub_zero,
    show a+2*h-h = a+h by ring, show a+4*h-h = a+2*h+h by ring,
    integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]

private lemma folded_integral {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hc : Continuous g) {A : Prop}
    (hn : ∀ x ∈ Icc (0:ℝ) h, 0 ≤ g x ∧ (x = 0 → A → 0 < g x)) :
    0 ≤ (∫ x in (0:ℝ)..h, g x) ∧ (A → 0 < ∫ x in (0:ℝ)..h, g x) := by
  have h0 := left_mem_Icc.mpr hh.le
  exact ⟨intervalIntegral.integral_nonneg hh.le (fun x hx => (hn x hx).1),
    fun ha => intervalIntegral.integral_pos hh hc.continuousOn
      (fun x hx => (hn x (Ioc_subset_Icc_self hx)).1) ⟨0,h0,(hn 0 h0).2 rfl ha⟩⟩

private lemma one_period {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ConvexOn ℝ (Icc 0 1) f) (ω a h : ℝ) (j : ℕ) (hw : 0 < ω) (hh : 0 < h)
    (ha : 0 ≤ a) (hb : a+4*h ≤ 1) (hωa : ω*a = j*(2*π)) (hωh : ω*(2*h) = π) :
    0 ≤ (∫ x in a..a+4*h, cos (ω*x) * f x) ∧
      (2*f (a+2*h) < f a + f (a+4*h) → 0 < ∫ x in a..a+4*h, cos (ω*x) * f x) := by
  rw [four_quarters _ (by fun_prop)]
  refine folded_integral hh (by fun_prop) ?_
  rintro x ⟨hx,hxh⟩
  have H : 0 ≤ cos (ω*x) := by
    refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · linarith [pi_pos,mul_nonneg hw.le hx]
    · linarith [mul_le_mul_of_nonneg_left hxh hw.le]
  have h₁ : cos (ω*(a+x)) = cos (ω*x) := by
    rw [mul_add,hωa,add_comm,cos_add_nat_mul_two_pi]
  have h₂ : cos (ω*(a+2*h-x)) = -cos (ω*x) := by
    rw [mul_sub,mul_add,hωa,hωh,add_sub_assoc,add_comm,cos_add_nat_mul_two_pi,cos_pi_sub]
  have h₃ : cos (ω*(a+2*h+x)) = -cos (ω*x) := by
    rw [mul_add,mul_add,hωa,hωh,add_assoc,add_comm,cos_add_nat_mul_two_pi,add_comm,cos_add_pi]
  have h₄ : cos (ω*(a+4*h-x)) = cos (ω*x) := by
    rw [mul_sub,mul_add,hωa,show ω*(4*h) = 2*π by linarith,
      add_sub_assoc,add_comm,cos_add_nat_mul_two_pi,sub_eq_add_neg,add_comm,
      cos_add_two_pi,cos_neg]
  have hp : f (a+2*h-x) + f (a+2*h+x) ≤ f (a+x) + f (a+4*h-x) :=
    pair_le hf ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      (by linarith) (by linarith) (by linarith) (by ring)
  rw [h₁,h₂,h₃,h₄]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp H]
  · rintro rfl h
    simp only [mul_zero,cos_zero,sub_zero,add_zero]
    linarith

theorem convex_cosine_bounds {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ConvexOn ℝ (Icc 0 1) f) (k : ℕ) (hk : 0 < k) :
    0 ≤ (∫ x in (0:ℝ)..1, cos (2*π*k*x) * f x) ∧
      (2*f (1/(2*k)) < f 0 + f (1/k) →
        0 < ∫ x in (0:ℝ)..1, cos (2*π*k*x) * f x) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let a (j : ℕ) := (j:ℝ) / k
  let h : ℝ := 1 / (4*k)
  have hpos : 0 < h := by unfold h; positivity
  have he (j : ℕ) : a (j+1) = a j + 4*h := by
    simp only [a,h,Nat.cast_add,Nat.cast_one]
    field_simp
  have H (j : ℕ) (hj : j < k) :
      0 ≤ (∫ x in a j..a (j+1), cos (2*π*k*x) * f x) ∧
        (2*f (a j+2*h) < f (a j) + f (a (j+1)) →
          0 < ∫ x in a j..a (j+1), cos (2*π*k*x) * f x) := by
    rw [he]
    apply one_period hc hf _ _ _ j (by positivity) hpos
    · unfold a
      positivity
    · rw [← he]
      exact (div_le_one hk').mpr (by exact_mod_cast hj)
    · unfold a
      field_simp
    · unfold h
      field_simp
      norm_num
  have hi (j : ℕ) (_ : j < k) : IntervalIntegrable
      (fun x : ℝ => cos (2*π*k*x) * f x) volume (a j) (a (j+1)) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hz : a 0 = 0 := by simp [a]
  have hi' := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [hz,show a k = 1 by exact div_self hk'.ne'] at hi'
  rw [← hi']
  refine ⟨Finset.sum_nonneg (fun j hj => (H j (Finset.mem_range.mp hj)).1),fun ht => ?_⟩
  refine Finset.sum_pos' (fun j hj => (H j (Finset.mem_range.mp hj)).1)
    ⟨0,Finset.mem_range.mpr hk,(H 0 hk).2 ?_⟩
  rw [hz,zero_add,show a (0+1) = 1/k by simp [a],
    show 2*h = 1/(2*k) by unfold h; field_simp; norm_num]
  exact ht

theorem convex_cosine_nonneg {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ConvexOn ℝ (Icc 0 1) f) (k : ℕ) (hk : 0 < k) :
    0 ≤ ∫ x in (0:ℝ)..1, cos (2*π*k*x) * f x :=
  (convex_cosine_bounds hc hf k hk).1

end RandomWalks.IntegerWalk
