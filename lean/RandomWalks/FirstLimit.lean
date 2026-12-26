import RandomWalks.OddGap

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Killed

/-! The exact upper limit of first-return ratios for a transitive
symmetric nonnegative operator of norm one with finite diagonal Green
sum. No separate assumptions on the first-return sequence appear. -/

open HilbertKernel
variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E} {o : V}
    (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ HilbertKernel.entry e P x y)
    (ht : Transitive e P o)

include he hb hP ht in
theorem full_radius (h1 : ‖P‖ = 1) (z : ℝ) (hz : 1 < z) :
    ¬ Summable (reweight z (moment P (e o))) := by
  have t := (normalized_even he hb hP ht (by rw [h1]; exact zero_lt_one)).2.2
  intro hs
  apply t (z^2) (by nlinarith)
  have h := hs.comp_injective (show Function.Injective (fun i : ℕ => 2*i) from
    fun i j hij => by dsimp at hij; omega)
  unfold reweight
  simpa only [Function.comp_def, reweight, moment, HilbertKernel.entry, h1, one_pow,
    div_one, ← pow_mul] using h

include he hb hP hn ht

theorem fixed_shifts (h1 : ‖P‖ = 1) (hp : Summable (moment P (e o)))
    (i j : ℕ) (hi : 0 < moment P (e o) i) (hj : 0 < moment P (e o) j)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ n in atTop, r * first P (e o) n ≤ first P (e o) (n-i-j) := by
  have hv := he.norm_eq_one o
  have H := renewal he hb hn o
  have hm := first_moment hP hv
  have hk := kill_symm hP (e o)
  have hc (x : E) : ‖kill P (e o) x‖ ≤ ‖x‖ := by
    simpa only [h1,one_mul] using kill_norm (P := P) hv x
  simp_rw [Nat.sub_sub]
  by_cases h : ∃ k, 0 < moment P (e o) (2*k+1)
  · obtain ⟨k,hk'⟩ := h
    obtain ⟨c,hc₀,hc₁,hg⟩ := gap_root h1 hk' (gap_power he hb hn h1 ht (2*k+1))
    have rad := H.first_radius hp (full_radius he hb hP ht h1)
    exact shift_iterate H.f_nonneg (fun _ h0 h1' =>
      one_shift hk hc H.f_nonneg hm rad (gap_kill hv hc₁ hg) hc₀ hc₁ h0 h1') _ hr hr'
  · push Not at h
    have hz (k : ℕ) : first P (e o) (2*k+1) = 0 :=
      le_antisymm ((H.first_le _).trans (h k)) (H.f_nonneg _)
    obtain ⟨a,ha⟩ := Nat.even_or_odd' i
    obtain ⟨b,hb'⟩ := Nat.even_or_odd' j
    have ti : i = 2*a := ha.resolve_right (fun e' => hi.not_ge (e' ▸ h a))
    have tj : j = 2*b := hb'.resolve_right (fun e' => hj.not_ge (e' ▸ h b))
    rw [ti,tj,← mul_add]
    filter_upwards [even_shift hk hc hm hz (a+b)] with n ht'
    exact (mul_le_of_le_one_left (H.f_nonneg _) hr'.le).trans ht'

theorem unit_limsup (h1 : ‖P‖ = 1) (hp : Summable (moment P (e o))) :
    limsup (fun n => first P (e o) n / moment P (e o) n)
      (atTop ⊓ principal {n | 0 < moment P (e o) n}) =
      (1 / ∑' n, moment P (e o) n)^2 := by
  have h := renewal he hb hn o
  obtain ⟨hl,hf⟩ := h.critical_mass hp
  exact h.critical_limsup hl hf (full_radius he hb hP ht h1)
    (fixed_shifts he hb hP hn ht h1 hp)

omit he hb hP hn ht in
theorem moment_scale (P : E →L[ℝ] E) (v : E) (z : ℝ) :
    moment (z • P) v = reweight z (moment P v) := by
  funext n
  rw [moment, smul_pow, ContinuousLinearMap.smul_apply, real_inner_smul_right,
    reweight, moment, mul_comm]

theorem critical_limsup (h0 : 0 < ‖P‖)
    (hs : Summable (reweight ‖P‖⁻¹ (moment P (e o)))) :
    limsup (fun n => first P (e o) n / moment P (e o) n)
      (atTop ⊓ principal {n | 0 < moment P (e o) n}) =
      (1 / ∑' n, reweight ‖P‖⁻¹ (moment P (e o)) n)^2 := by
  let z := ‖P‖⁻¹
  have hz := inv_pos.mpr h0
  have eq (x y : V) : HilbertKernel.entry e (z • P) x y =
      z * HilbertKernel.entry e P x y := by
    rw [HilbertKernel.entry, ContinuousLinearMap.smul_apply, real_inner_smul_right,
      HilbertKernel.entry]
  have htr : Transitive e (z • P) o := by
    intro x
    obtain ⟨g,hg,hu⟩ := ht x
    exact ⟨g,hg,fun y w => by rw [eq,eq,hu]⟩
  have hsym : (z • P).IsSymmetric := by
    intro x y
    change ⟪(z • P) x,y⟫ = ⟪x,(z • P) y⟫
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hP.apply_clm]
  have h1 : ‖z • P‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hz.le, inv_mul_cancel₀ h0.ne']
  have h := unit_limsup he hb hsym
    (fun x y => by rw [eq]; exact mul_nonneg hz.le (hn x y)) htr h1
    (by rw [moment_scale]; exact hs)
  rw [first_scale, moment_scale] at h
  have ratio : (fun n => reweight z (first P (e o)) n / reweight z (moment P (e o)) n) =
      fun n => first P (e o) n / moment P (e o) n :=
    funext fun n => mul_div_mul_right _ _ (pow_pos hz n).ne'
  have support : {n | 0 < reweight z (moment P (e o)) n} = {n | 0 < moment P (e o) n} :=
    Set.ext fun n => mul_pos_iff_of_pos_right (pow_pos hz n)
  rw [ratio,support] at h
  exact h

end Killed
end RandomWalks
