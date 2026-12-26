import RandomWalks.DimensionRenewal

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Dimension

variable {p f u : Seq} {b d : ℝ}

/-- The spectral dimension uses even times. We require eventual
positivity to exclude a spurious dimension from the value of log at zero. -/
def Spectral (p : Seq) (d : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < evenPart p n) ∧
  Tendsto (fun n : ℕ => -2*log (evenPart p n)/log n) atTop (𝓝 d)

lemma log_decay {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    log (decay b n) = log n * (-b) := by
  rw [decay,Real.rpow_def_of_pos (by positivity),log_exp]

theorem low_dimension (hd : Spectral p d) (hl : d < 2) : ¬ Summable (evenPart p) := by
  intro hs
  apply ((summable_decay 1).not.mpr (lt_irrefl _))
  apply summable_compare (decay_nonneg _) _ hs
  filter_upwards [hd.1,hd.2.eventually_lt_const hl,eventually_ge_atTop 2] with n hp ht hn
  have hlog := log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
  rw [←log_le_log_iff (decay_pos _ (by omega)) hp,log_decay (by omega)]
  linarith only [(div_lt_iff₀ hlog).mp ht]

theorem high_dimension (hp : ∀ i, 0 ≤ p i) (hd : Spectral p d) (hl : 2 < d) :
    Summable (evenPart p) := by
  let r := (d+2)/4
  have hr : 1 < r := by unfold r; linarith
  have ht : 2*r < d := by unfold r; linarith
  apply summable_compare (fun i => hp (2*i)) _ ((summable_decay r).mpr hr)
  filter_upwards [hd.1,hd.2.eventually_const_lt ht,eventually_ge_atTop 2] with n hn hu hN
  have hlog := log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
  change evenPart p n ≤ decay r n
  rw [←log_le_log_iff hn (decay_pos _ (by omega)),log_decay (by omega)]
  linarith only [(lt_div_iff₀ hlog).mp hu]

theorem noncritical (h : Renewal p f) (hp : ∀ i, p i ≤ 1)
    (ho : ∀ i, p (2*i+1) ≤ p (2*i)) (hd : Spectral p d) (hne : d ≠ 2) :
    (∑' i, f i) = 1 ↔ d < 2 := by
  rw [h.return_iff hp,summable_even h.p_nonneg ho]
  exact ⟨fun hs => lt_of_not_ge (fun hg =>
    hs (high_dimension h.p_nonneg hd (lt_of_le_of_ne hg (Ne.symm hne)))),low_dimension hd⟩

/-- Two-sided bounds for n h(n) in terms of a power of log n. -/
def LogProfile (u : Seq) (b : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c * (log n)^(-b) ≤ n*u n ∧ n*u n ≤ C * (log n)^(-b)

theorem log_dyadic (h : LogProfile u b) :
    Summable (dyadic u) ↔ 1 < b := by
  obtain ⟨c,C,hc,hC,ht⟩ := h
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have he : ∀ᶠ j in atTop, c*(log 2)^(-b) * decay b j ≤ dyadic u j ∧
      dyadic u j ≤ C*(log 2)^(-b) * decay b j := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2)).eventually ht]
      with j hj
    simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow,Real.mul_rpow (Nat.cast_nonneg j) h2.le] at hj
    unfold dyadic decay
    rw [mul_right_comm c,mul_right_comm C,mul_assoc,mul_assoc C]
    exact hj
  rw [←summable_decay]
  constructor
  · intro hs
    apply summable_compare (decay_nonneg b) _ (hs.mul_left (c*(log 2)^(-b))⁻¹)
    filter_upwards [he] with j hj
    exact (le_inv_mul_iff₀ (by positivity : 0 < c*(log 2)^(-b))).mpr hj.1
  · intro hs
    have hpos : ∀ᶠ j in atTop, 0 ≤ dyadic u j :=
      he.mono fun j hj => (mul_nonneg (by positivity) (decay_nonneg b j)).trans hj.1
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hpos.and he)
    apply (summable_nat_add_iff k).mp
    exact Summable.of_nonneg_of_le (fun j => (hk (j+k) (by omega)).1)
      (fun j => (hk (j+k) (by omega)).2.2)
      ((summable_nat_add_iff k).mpr (hs.mul_left (C*(log 2)^(-b))))

lemma log_scale : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_smaller : Tendsto (fun n : ℕ => log (log n) / log n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [log_scale.eventually (eventually_gt_atTop ((2/ε)^2+1))]
    with n hn
  have hp : 0 < log n := by linarith only [hn,sq_nonneg (2/ε)]
  have hs := sqrt_pos.mpr hp
  have hx : 2/ε ≤ √(log n) := le_sqrt_of_sq_le (by linarith only [hn])
  have hlog := log_nonneg (by linarith only [hn,sq_nonneg (2/ε)] : 1 ≤ log n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hlog hp.le),div_lt_iff₀ hp]
  have h := log_le_sub_one_of_pos hs
  have hu := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hx) hs.le
  rw [←mul_assoc,←sq,sq_sqrt hp.le] at hu
  linarith only [h,hu,log_sqrt hp.le]

lemma log_limit (c b : ℝ) :
    Tendsto (fun n : ℕ => 2 + 2*b*(log (log n)/log n) - (2*log c)/log n)
      atTop (𝓝 2) := by
  have h := ((tendsto_const_nhds (x := (2:ℝ))).add
    (log_smaller.const_mul (2*b))).sub ((tendsto_const_nhds (x := 2*log c)).div_atTop log_scale)
  simpa only [mul_zero,add_zero,sub_zero] using h

theorem critical_dimension (h : LogProfile (evenPart p) b) : Spectral p 2 := by
  obtain ⟨c,C,hc,hC,ht⟩ := h
  have hp : ∀ᶠ n in atTop, 0 < evenPart p n := by
    filter_upwards [ht,log_scale.eventually (eventually_gt_atTop 0)] with n hn hlog
    exact pos_of_mul_pos_right ((show 0 < c*(log n)^(-b) by positivity).trans_le hn.1)
      (by positivity)
  refine ⟨hp,?_⟩
  have w : ∀ᶠ n : ℕ in atTop,
      2 + 2*b*(log (log n)/log n) - (2*log C)/log n ≤
        -2*log (evenPart p n)/log n ∧
      -2*log (evenPart p n)/log n ≤
        2 + 2*b*(log (log n)/log n) - (2*log c)/log n := by
    filter_upwards [ht,hp,log_scale.eventually (eventually_gt_atTop 0),
      eventually_ge_atTop 2] with n hn hu hlog hN
    have t := log_le_log (by positivity : 0 < c*(log n)^(-b)) hn.1
    have v := log_le_log (by positivity : 0 < n*evenPart p n) hn.2
    have e (a : ℝ) (ha : 0 < a) :
        log (a*(log n)^(-b)) = log a + log (log n)*(-b) := by
      rw [log_mul ha.ne' (by positivity),Real.rpow_def_of_pos hlog,log_exp]
    rw [e _ hc,log_mul (by positivity) hu.ne'] at t
    rw [e _ hC,log_mul (by positivity) hu.ne'] at v
    constructor <;> field_simp <;> linarith only [t,v]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_limit C b) (log_limit c b)
    (w.mono fun _ t => t.1) (w.mono fun _ t => t.2)

theorem critical_return (h : Renewal p f) (hp : ∀ i, p i ≤ 1)
    (ho : ∀ i, p (2*i+1) ≤ p (2*i)) (hm : Antitone (evenPart p))
    (hc : LogProfile (evenPart p) b) :
    Spectral p 2 ∧ ((∑' i, f i) = 1 ↔ b ≤ 1) := by
  exact ⟨critical_dimension hc,by rw [return_dyadic h hp ho hm,log_dyadic hc,not_lt]⟩

end Dimension
end RandomWalks
