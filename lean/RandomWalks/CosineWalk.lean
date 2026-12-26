import RandomWalks.CosineMass
import RandomWalks.CountingKernel

open MeasureTheory AddCircle
open scoped ComplexConjugate Real Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! Fourier inversion as a convolution identity for the symmetric
stochastic kernel on the integers. -/

lemma cosineCoeff_mul {f g : UnitAddCircle → ℝ}
    (hc : Continuous f) (he : ∀ x, f (-x) = f x)
    {p : ℤ → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hf : ∀ t, HasSum (fun k => (p k : ℂ) * fourier k t) (f t : ℂ))
    (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ 1) (hge : ∀ x, g (-x) = g x)
    (j : ℤ) :
    HasSum (fun k => p k * cosineCoeff g (j-k))
      (cosineCoeff (fun x => f x * g x) j) := by
  let F (k : ℤ) (x : UnitAddCircle) :=
    fourier (-j) x * ((p k : ℂ) * fourier k x) * (g x : ℂ)
  let G (x : UnitAddCircle) := fourier (-j) x * (f x : ℂ) * (g x : ℂ)
  have hF (k : ℤ) : AEStronglyMeasurable (F k) haarAddCircle :=
    (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable
  have hbound (k : ℤ) : ∀ᵐ x ∂haarAddCircle, ‖F k x‖ ≤ p k := by
    refine ae_of_all _ fun x => ?_
    simp only [F,norm_mul,fourier_apply,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hp k),one_mul,mul_one]
    exact mul_le_of_le_one_right (hp k) (hgb x)
  have hlim : ∀ᵐ x ∂haarAddCircle, HasSum (fun k => F k x) (G x) :=
    ae_of_all _ fun x => ((hf x).mul_left
      (fourier (-j) x)).mul_right (g x : ℂ)
  have hI := hasSum_integral_of_dominated_convergence
    (F := F) (f := G) (μ := haarAddCircle) (fun k _ => p k) hF hbound
    (ae_of_all _ fun _ => hs) (integrable_const _) hlim
  have hi (k : ℤ) : (∫ x, F k x ∂haarAddCircle) =
      ((p k * cosineCoeff g (j-k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,← fourierCoeff_even hgc hge,fourierCoeff]
    refine Eq.trans ?_ (integral_const_mul (μ := haarAddCircle) (p k : ℂ)
      (fun t : UnitAddCircle => fourier (-(j-k)) t • (g t : ℂ)))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [show -(j-k) = -j+k by omega,fourier_add,smul_eq_mul,F]
    ring
  have hfg : ∀ x, (fun y => f y * g y) (-x) = (fun y => f y * g y) x :=
    fun x => by simp only [he,hge]
  have hG : (∫ x, G x ∂haarAddCircle) = (cosineCoeff (fun x => f x * g x) j : ℂ) := by
    rw [← fourierCoeff_even (f := fun x => f x * g x) (hc.mul hgc) hfg,fourierCoeff]
    simp only [G,Complex.ofReal_mul,smul_eq_mul,mul_assoc]
  simp_rw [hi,hG] at hI
  exact Complex.hasSum_ofReal.mp hI

/-- Stochasticity and translation invariance. The kernel already includes
symmetry, nonnegativity and summability of each row. -/
structure IsWalk (K : Counting.Kernel ℤ) : Prop where
  mass : ∀ x, HasSum (K.q x) 1
  step : ∀ x y, K.q x y = K.q 0 (y-x)

theorem powers_of_fourier {K : Counting.Kernel ℤ} (hK : IsWalk K)
    {f : UnitAddCircle → ℝ} (hc : Continuous f) (hb : ∀ t, |f t| ≤ 1)
    (he : ∀ t, f (-t) = f t)
    (hf : ∀ t, HasSum (fun k => (K.q 0 k : ℂ) * fourier k t) (f t : ℂ)) :
    ∀ (n : ℕ) (x y : ℤ), K.power n x y = cosineCoeff (fun t => f t ^ n) (y-x) := by
  intro n x y
  induction n generalizing x with
  | zero =>
    simp only [Counting.Kernel.power,pow_zero,cosineCoeff_one,sub_eq_zero]
    simp [eq_comm]
  | succ n ih =>
    have hg : ∀ t, |f t ^ n| ≤ 1 := fun t => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hb t)
    have hm := cosineCoeff_mul hc he (K.nonneg 0) (K.rows 0) hf
      (show Continuous (fun t => f t ^ n) by fun_prop) hg
      (fun t => by simp only [he]) (y-x)
    have hr := (Equiv.subRight x).hasSum_iff.mpr hm
    rw [Counting.Kernel.power]
    simp only [hK.step x,ih,pow_succ']
    simpa only [Function.comp_apply,Equiv.subRight_apply,sub_sub_sub_cancel_right] using hr.tsum_eq

theorem walk_of_cosineCoeff {f : UnitAddCircle → ℝ}
    (hc : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ x, f (-x) = f x) (hp : ∀ k, 0 ≤ cosineCoeff f k)
    (h0 : f 0 = 1) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧
      ∀ (n : ℕ) (x y : ℤ), K.power n x y = cosineCoeff (fun t => f t ^ n) (y-x) := by
  have hm := cosineCoeff_mass hc (fun x => (hb x).2) he hp h0
  have hrow (x : ℤ) : HasSum (fun y => cosineCoeff f (y-x)) 1 :=
    (Equiv.subRight x).hasSum_iff.mpr hm
  let K : Counting.Kernel ℤ :=
    { q := fun x y => cosineCoeff f (y-x)
      B := 1
      nonneg := fun _ _ => hp _
      symm := fun x y => by rw [← neg_sub x y,cosineCoeff_neg]
      rows := fun x => (hrow x).summable
      bound := fun x => (hrow x).tsum_eq.le
      B_nonneg := zero_le_one }
  have hK : IsWalk K := ⟨hrow,fun x y => by simp only [K,sub_zero]⟩
  refine ⟨K,hK,powers_of_fourier hK hc (fun t => ?_) he ?_⟩
  · rw [abs_of_nonneg (hb t).1]
    exact (hb t).2
  · simpa only [K,sub_zero] using cosineCoeff_fourier hc (fun t => (hb t).2) he hp

end RandomWalks.IntegerWalk
