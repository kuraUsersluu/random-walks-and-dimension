import RandomWalks.CosineWalk
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory AddCircle Set
open scoped ComplexConjugate Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The Fourier representation for an arbitrary symmetric convolution
walk. Only continuity at the origin is needed to test the upper endpoint
of a proposed mixing law. -/

theorem walk_symbol {K : Counting.Kernel ℤ} (hK : IsWalk K) :
    ∃ f : UnitAddCircle → ℝ, Continuous f ∧ f 0 = 1 ∧ (∀ t, |f t| ≤ 1) ∧
      ∀ n : ℕ, K.power n 0 0 = ∫ t, f t ^ n ∂haarAddCircle := by
  let z (k : ℤ) (t : UnitAddCircle) := (K.q 0 k : ℂ) * fourier k t
  let g (t : UnitAddCircle) := ∑' k, z k t
  have hn (k : ℤ) (t : UnitAddCircle) : ‖z k t‖ = K.q 0 k := by
    simp only [z,norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (K.nonneg _ _)]
  have hs (t : UnitAddCircle) : Summable (fun k => ‖z k t‖) := by
    simp_rw [hn]
    exact K.rows 0
  have hc : Continuous g := continuous_tsum (f := z) (fun _ => by unfold z; fun_prop)
    (K.rows 0) (fun k t => (hn k t).le)
  have hb (t : UnitAddCircle) : |(g t).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm (hs t)).trans ?_)
    simp_rw [hn]
    exact (hK.mass 0).tsum_eq.le
  have hsym (k : ℤ) : K.q 0 (-k) = K.q 0 k := by
    rw [← zero_sub,hK.step k 0 |>.symm,K.symm]
  have he (t : UnitAddCircle) : g (-t) = g t := by
    refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k => z k t))
    refine tsum_congr fun k => ?_
    change z k (-t) = z (-k) t
    simp only [z,hsym,fourier_apply,neg_smul,smul_neg]
  have hr (t : UnitAddCircle) : conj (g t) = g t := by
    unfold g
    rw [Complex.conj_tsum]
    refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k => z k t))
    refine tsum_congr fun k => ?_
    change conj (z k t) = z (-k) t
    simp only [z,hsym,map_mul,Complex.conj_ofReal,fourier_neg]
  have hrep (t : UnitAddCircle) : HasSum (fun k => z k t) ((g t).re : ℂ) := by
    have h : ((g t).re : ℂ) = g t :=
      Complex.ext rfl (Complex.conj_eq_iff_im.mp (hr t)).symm
    rw [h]
    exact (Summable.of_norm (hs t)).hasSum
  have hcr : Continuous (fun t => (g t).re) := Complex.continuous_re.comp hc
  refine ⟨fun t => (g t).re,hcr,?_,hb,?_⟩
  · have h := Complex.hasSum_re (hrep 0)
    simp only [z,fourier_eval_zero,mul_one,Complex.ofReal_re] at h
    exact h.unique (hK.mass 0)
  · intro n
    rw [powers_of_fourier hK hcr hb (fun t => congrArg Complex.re (he t)) hrep n 0 0,
      sub_self,cosineCoeff_zero]

theorem IsWalk.return_bounds {K : Counting.Kernel ℤ} (hK : IsWalk K) :
    (∀ n, K.power n 0 0 ≤ 1) ∧ (∀ n, K.power (2*n+1) 0 0 ≤ K.power (2*n) 0 0) := by
  obtain ⟨f,hc,_,hb,he⟩ := walk_symbol hK
  have hi (n : ℕ) : Integrable (fun t => f t ^ n) haarAddCircle :=
    circle_integrable (by fun_prop)
  constructor
  · intro n
    rw [he]
    have h := integral_mono (hi n) (integrable_const (1:ℝ)) (fun t => by
      exact (le_abs_self _).trans ((abs_pow _ _).trans_le
        (pow_le_one₀ (abs_nonneg _) (hb t))))
    simpa using h
  · intro n
    rw [he,he]
    refine integral_mono (hi _) (hi _) fun t => ?_
    simp only [pow_succ]
    exact mul_le_of_le_one_right ((even_two.mul_right n).pow_nonneg _)
      ((le_abs_self _).trans (hb t))

lemma even_return_lower {K : Counting.Kernel ℤ} (hK : IsWalk K)
    {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * r^(2*n) ≤ K.power (2*n) 0 0 := by
  obtain ⟨f,hc,h0,_,he⟩ := walk_symbol hK
  let U := {x | r < f x}
  have hu : IsOpen U := isOpen_lt continuous_const hc
  have hn : U.Nonempty := ⟨0,show r < f 0 by rw [h0]; exact hr.2⟩
  have hm : 0 < haarAddCircle U := hu.measure_pos _ hn
  refine ⟨haarAddCircle.real U,ENNReal.toReal_pos hm.ne' (measure_ne_top _ _),fun n => ?_⟩
  rw [he,← smul_eq_mul,← integral_indicator_const _ hu.measurableSet]
  refine integral_mono ((integrable_const _).indicator hu.measurableSet)
    (circle_integrable (by fun_prop)) fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact pow_le_pow_left₀ hr.1 (le_of_lt hx) _
  · rw [indicator_of_notMem hx]
    exact (even_two.mul_right n).pow_nonneg _

theorem necessary_endpoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hb : ∀ᵐ w ∂μ, X w ∈ Icc (0:ℝ) 1)
    {K : Counting.Kernel ℤ} (hK : IsWalk K)
    (he : ∀ n : ℕ, K.power n 0 0 = (∫ w, X w ^ n ∂μ) / ((n:ℝ)+1)) :
    ∀ t ∈ Ico (0:ℝ) 1, 0 < μ {w | t < X w} := by
  intro t ht
  by_contra h
  have hu : ∀ᵐ w ∂μ, X w ≤ t := by
    rw [ae_iff]
    simpa only [not_le] using nonpos_iff_eq_zero.mp (not_lt.mp h)
  obtain ⟨r,hr,hr'⟩ := exists_between ht.2
  have hr0 := ht.1.trans_lt hr
  obtain ⟨c,hc,hl⟩ := even_return_lower hK ⟨hr0.le,hr'⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
  have hnum : (∫ w, X w ^ (2*n) ∂μ) ≤ r^(2*n) := by
    have hm : ∀ᵐ w ∂μ, X w ^ (2*n) ≤ r^(2*n) := by
      filter_upwards [hu,hb] with w hw hw'
      exact pow_le_pow_left₀ hw'.1 (hw.trans hr.le) _
    have hnn : ∀ᵐ w ∂μ, 0 ≤ X w ^ (2*n) := ae_of_all _ fun _ =>
      (even_two.mul_right n).pow_nonneg _
    simpa using integral_mono_of_nonneg hnn (integrable_const _) hm
  have hp : 0 < ((2*n:ℕ):ℝ)+1 := by positivity
  have hlow := hl n
  rw [he] at hlow
  have hbound := ((le_div_iff₀ hp).mp hlow).trans hnum
  rw [mul_right_comm] at hbound
  have hcontra := le_of_mul_le_mul_right (hbound.trans_eq (one_mul _).symm) (pow_pos hr0 _)
  push_cast at hcontra
  nlinarith [(div_lt_iff₀ hc).mp hn]

end RandomWalks.IntegerWalk
