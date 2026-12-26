import RandomWalks.ConvexCosine
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory AddCircle
open scoped ComplexConjugate Real Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Nonnegative Fourier coefficients of a continuous even function.
An integral against the square of a finite sum controls the mass over
any finite set. Absolute summability then gives inversion at zero. -/

def cosineCoeff (f : UnitAddCircle → ℝ) (k : ℤ) : ℝ :=
  ∫ x : UnitAddCircle, (fourier k x).re * f x ∂haarAddCircle

lemma cosineCoeff_neg (f : UnitAddCircle → ℝ) (k : ℤ) :
    cosineCoeff f (-k) = cosineCoeff f k := by
  simp only [cosineCoeff, fourier_neg, Complex.conj_re]

lemma circle_integrable {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma square_sum (S : Finset ℤ) (x : UnitAddCircle) :
    (∑ i ∈ S, ∑ j ∈ S, (fourier (i-j) x).re) = ‖∑ i ∈ S, fourier i x‖^2 := by
  have H := congrArg Complex.re (Complex.mul_conj (∑ i ∈ S, fourier i x))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, map_sum, Finset.sum_mul] at H
  simp only [Finset.mul_sum, Complex.re_sum, ← fourier_neg, ← fourier_add,
    ← sub_eq_add_neg] at H
  exact H

lemma cosineCoeff_one (k : ℤ) :
    cosineCoeff (fun _ => 1) k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [cosineCoeff,fourier_zero,Complex.one_re,mul_one]
    simp
  rw [if_neg hk,cosineCoeff]
  simp only [mul_one]
  have H : (∫ x : UnitAddCircle, fourier k x ∂haarAddCircle) = 0 :=
    integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hk one_pos)
  have h := integral_re (circle_integrable (fourier k).continuous)
  exact h.trans (congrArg Complex.re H)

private lemma sum_coeff_eq {f : UnitAddCircle → ℝ} (hc : Continuous f) (S : Finset ℤ) :
    (∑ i ∈ S, ∑ j ∈ S, cosineCoeff f (i-j)) =
    ∫ x : UnitAddCircle, ‖∑ i ∈ S, fourier i x‖^2 * f x ∂haarAddCircle := by
  simp_rw [← square_sum S,Finset.sum_mul]
  have hi (i j : ℤ) : Integrable (fun x : UnitAddCircle =>
      (fourier (i-j) x).re * f x) haarAddCircle := circle_integrable (by fun_prop)
  rw [integral_finset_sum S (fun i _ => integrable_finset_sum S (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => (integral_finset_sum S (fun j _ => hi i j)).symm

private lemma sum_coeff_le {f : UnitAddCircle → ℝ} (hc : Continuous f)
    (hb : ∀ x, f x ≤ 1) (S : Finset ℤ) :
    (∑ i ∈ S, ∑ j ∈ S, cosineCoeff f (i-j)) ≤ (S.card : ℝ) := by
  have he : (∑ i ∈ S, ∑ j ∈ S, cosineCoeff (fun _ => 1) (i-j)) = (S.card : ℝ) := by
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [cosineCoeff_one,sub_eq_zero,hi]
      _ = _ := by simp
  rw [← he,sum_coeff_eq hc,sum_coeff_eq continuous_const]
  exact integral_mono (circle_integrable (by fun_prop)) (circle_integrable (by fun_prop))
    fun x => mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)

private lemma summable_of_square_bound {p : ℤ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hb : ∀ S : Finset ℤ, (∑ i ∈ S, ∑ j ∈ S, p (i-j)) ≤ S.card) :
    Summable p := by
  apply summable_of_sum_le (c := 2) hp
  intro S
  let n : ℤ := ∑ i ∈ S, (i.natAbs : ℤ)
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => by positivity
  let T := Finset.Icc (-n) n
  let U := Finset.Icc (-(2*n)) (2*n)
  have hsub : T ⊆ U := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hj (i : ℤ) (hi : i ∈ T) : (∑ k ∈ S, p k) ≤ ∑ j ∈ U, p (i-j) := by
    have hs : S.image (fun k => i-k) ⊆ U := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hb' : (k.natAbs : ℤ) ≤ n :=
        Finset.single_le_sum (f := fun l : ℤ => (l.natAbs : ℤ)) (fun _ _ => by positivity) hk
      rw [Finset.mem_Icc] at hi ⊢
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun j => p (i-j))
      (fun _ _ _ => hp _))
    rw [Finset.sum_image (fun _ _ _ _ he => sub_right_injective he)]
    simp only [sub_sub_cancel,le_refl]
  have hm := (Finset.sum_le_sum hj).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hp _)).trans (hb U))
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  have hT : 0 < (T.card : ℝ) := by
    have ht : 0 < T.card := Finset.card_pos.mpr ⟨0,Finset.mem_Icc.mpr ⟨by omega,hn⟩⟩
    exact_mod_cast ht
  have hu : U.card ≤ T.card * 2 := by
    simp only [U,T,Int.card_Icc]
    omega
  exact le_of_mul_le_mul_left (hm.trans (by exact_mod_cast hu)) hT

lemma cosineCoeff_summable {f : UnitAddCircle → ℝ} (hc : Continuous f)
    (hb : ∀ x, f x ≤ 1) (hp : ∀ k, 0 ≤ cosineCoeff f k) :
    Summable (cosineCoeff f) :=
  summable_of_square_bound hp (sum_coeff_le hc hb)

lemma cosineCoeff_zero (f : UnitAddCircle → ℝ) :
    cosineCoeff f 0 = ∫ x, f x ∂haarAddCircle := by
  simp only [cosineCoeff,fourier_zero,Complex.one_re,one_mul]

lemma fourierCoeff_even {f : UnitAddCircle → ℝ} (hc : Continuous f)
    (he : ∀ x, f (-x) = f x) (k : ℤ) :
    fourierCoeff (fun x => (f x : ℂ)) k = ↑(cosineCoeff f k) := by
  let g (x : UnitAddCircle) := fourier (-k) x * (f x : ℂ)
  have hr : (∫ x, g x ∂haarAddCircle).re = cosineCoeff f k := by
    have h := integral_re (circle_integrable (f := g) (by unfold g; fun_prop))
    simp only [RCLike.re_to_complex] at h
    refine h.symm.trans ?_
    simp only [g,cosineCoeff,fourier_neg,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.conj_re]
  have hneg (x : UnitAddCircle) : g (-x) = conj (g x) := by
    have h : fourier (-k) (-x) = fourier k x := by
      simp only [fourier_apply,neg_smul,smul_neg,neg_neg]
    unfold g
    rw [h,he,map_mul,Complex.conj_ofReal,fourier_neg,starRingEnd_self_apply]
  have hi : conj (∫ x, g x ∂haarAddCircle) = ∫ x, g x ∂haarAddCircle := by
    refine (integral_conj (f := g) (μ := haarAddCircle)).symm.trans ?_
    exact (integral_congr_ae (Filter.Eventually.of_forall (fun x => (hneg x).symm))).trans
      (integral_neg_eq_self g haarAddCircle)
  exact Complex.ext hr (Complex.conj_eq_iff_im.mp hi)

theorem cosineCoeff_fourier {f : UnitAddCircle → ℝ} (hc : Continuous f)
    (hb : ∀ x, f x ≤ 1) (he : ∀ x, f (-x) = f x)
    (hp : ∀ k, 0 ≤ cosineCoeff f k) (x : UnitAddCircle) :
    HasSum (fun i => (cosineCoeff f i : ℂ) * fourier i x) (f x : ℂ) := by
  let g : C(UnitAddCircle,ℂ) := ⟨fun y => (f y : ℂ),by fun_prop⟩
  have h (i : ℤ) : fourierCoeff g i = (cosineCoeff f i : ℂ) :=
    fourierCoeff_even hc he i
  have hs : Summable (fourierCoeff g) := by
    simp_rw [funext h]
    exact (Complex.hasSum_ofReal.mpr (cosineCoeff_summable hc hb hp).hasSum).summable
  have H := has_pointwise_sum_fourier_series_of_summable hs x
  simp only [h,smul_eq_mul] at H
  exact H

lemma cosineCoeff_mass {f : UnitAddCircle → ℝ} (hc : Continuous f)
    (hb : ∀ x, f x ≤ 1) (he : ∀ x, f (-x) = f x)
    (hp : ∀ k, 0 ≤ cosineCoeff f k) (h0 : f 0 = 1) :
    HasSum (cosineCoeff f) 1 := by
  have h := Complex.hasSum_re (cosineCoeff_fourier hc hb he hp 0)
  simpa only [fourier_eval_zero,mul_one,Complex.ofReal_re,h0] using h

end RandomWalks.IntegerWalk
