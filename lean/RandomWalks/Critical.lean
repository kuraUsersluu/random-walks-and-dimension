import RandomWalks.Excursion
import Mathlib.Topology.Order.IntermediateValue

open Filter Finset
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks

/-! At the convergence parameter we use the coefficient sequences after
exponential rescaling. All the arguments apply to a defective renewal.
The lower bound for the upper limit needs no regularity of the coefficients. -/

/-- Exponential weighting commutes with renewal. -/
def reweight (z : ℝ) (p : Seq) : Seq := fun n => p n * z^n

@[simp] theorem reweight_one (p : Seq) : reweight 1 p = p := by
  funext n
  simp [reweight]

theorem continuous_cumul_reweight (p : Seq) (m : ℕ) :
    Continuous (fun z => cumul (reweight z p) m) := by
  unfold cumul reweight
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow i)

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

theorem reweighted {z : ℝ} (hz : 0 ≤ z) :
    Renewal (reweight z p) (reweight z f) := by
  refine ⟨fun n => mul_nonneg (h.p_nonneg n) (pow_nonneg hz _),
    fun n => mul_nonneg (h.f_nonneg n) (pow_nonneg hz _), by simp [reweight, h.f_zero], ?_⟩
  funext n
  change p n * z^n = unitMass n + conv (reweight z f) (reweight z p) n
  rw [show p n = unitMass n + conv f p n from congrFun h.equation n, add_mul]
  congr 1
  · cases n <;> simp [unitMass]
  · unfold conv reweight
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have t : z^n = z^i * z^(n-i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [t]
    ring

theorem first_le (n : ℕ) : f n ≤ p n := by
  cases n with
  | zero => rw [h.f_zero, h.initial]; exact zero_le_one
  | succ n =>
    simpa [cumul, h.initial] using
    h.bridge_upper (n := n + 1) (a := 0) (by omega)
      (fun i hi hi' => le_of_eq (congrArg f (by omega : n+1 = i)))

omit h in
private theorem difference_le {m N : ℕ} {z c : ℝ} (hz : 0 ≤ z) (hm : m ≤ N)
    (ht : ∀ i, m ≤ i → f i ≤ c * p i) :
    cumul (reweight z f) N - c * cumul (reweight z p) N ≤
      cumul (reweight z f) m - c * cumul (reweight z p) m := by
  induction N, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ N hn ih =>
    unfold cumul at *
    rw [sum_range_succ _ (N+1), sum_range_succ _ (N+1)]
    unfold reweight at *
    linarith only [ih, mul_le_mul_of_nonneg_right (ht (N+1) (by omega)) (pow_nonneg hz (N+1))]

/-- A strict improvement over the critical coefficient bound extends
the radius of convergence of the ordinary renewal series. -/
theorem radius_extension {l c : ℝ} (hl : 0 < l) (hf : HasSum f (1-l))
    (hc : 0 ≤ c) (hc' : c < l^2)
    (ht : ∀ᶠ i in atTop, f i ≤ c * p i) :
    ∃ z : ℝ, 1 < z ∧ Summable (reweight z p) := by
  have hp : HasSum p (1/l) := by
    simpa using h.green_sum hf (by linarith)
  obtain ⟨s, hs, hs'⟩ := exists_between ((div_lt_iff₀ hl).mpr (by nlinarith : c < l*l))
  have sp := lt_of_le_of_lt (div_nonneg hc hl.le) hs
  have gap : s * ((1-l) - c * (1/l)) < s*(1-s)-c := by
    apply (mul_lt_mul_iff_right₀ hl).mp
    have e : l * (1/l) = 1 := by field_simp
    have t := mul_pos (sub_pos.mpr hs') (sub_pos.mpr ((div_lt_iff₀ hl).mp hs))
    linear_combination t - s*c*e
  have lim := ((cumul_limit hf).sub ((cumul_limit hp).const_mul c)).const_mul s
  obtain ⟨k,hk⟩ := eventually_atTop.1 ht
  obtain ⟨m, hsmall, hm⟩ := ((lim.eventually_lt_const gap).and (eventually_ge_atTop k)).exists
  have htail (i : ℕ) (hi : m ≤ i) := hk i (hm.trans hi)
  let D := fun z => s * (cumul (reweight z f) m - c * cumul (reweight z p) m)
  have cd : Continuous D :=
    continuous_const.mul ((continuous_cumul_reweight f m).sub
      (continuous_const.mul (continuous_cumul_reweight p m)))
  have small : D 1 < s*(1-s)-c := by simpa [D] using hsmall
  obtain ⟨ε, he, hd⟩ := Metric.mem_nhds_iff.mp
    (show {z | D z < s*(1-s)-c} ∈ 𝓝 (1 : ℝ) from
      cd.continuousAt.eventually_lt_const small)
  let z₀ := 1+ε/2
  have hz₀ : 1 < z₀ := by unfold z₀; linarith
  have bd (N : ℕ) (hN : m ≤ N) : cumul (reweight z₀ f) N < 1-s := by
    by_contra! hn
    have left : cumul (reweight 1 f) N ≤ 1-s := by
      rw [reweight_one]
      exact (cumul_le h.f_nonneg hf N).trans (by linarith)
    obtain ⟨z, ⟨hz, hz'⟩, hy⟩ := intermediate_value_Icc hz₀.le
      (continuous_cumul_reweight f N).continuousOn (show 1-s ∈ Set.Icc _ _ from ⟨left, hn⟩)
    have d : D z < s*(1-s)-c := by
      apply hd
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ z-1)]
      unfold z₀ at hz'
      linarith
    have h0 : 0 ≤ z := by linarith
    have hpN := (h.reweighted h0).escape_bound N
    unfold survival at hpN
    change cumul (reweight z f) N = 1-s at hy
    rw [hy] at hpN
    have diff := difference_le h0 hN htail
    rw [hy] at diff
    unfold D at d
    linarith only [d, mul_le_mul_of_nonneg_left diff sp.le, mul_le_mul_of_nonneg_left hpN hc]
  refine ⟨z₀, hz₀, ?_⟩
  have hz := h.reweighted (show 0 ≤ z₀ by linarith)
  by_contra ns
  have inf := ((not_summable_iff_tendsto_nat_atTop_of_nonneg hz.p_nonneg).mp ns).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN, hi⟩ := ((eventually_ge_atTop m).and
    (inf.eventually (eventually_gt_atTop (1/s)))).exists
  change 1/s < cumul (reweight z₀ p) N at hi
  have hb := hz.escape_bound N
  unfold survival at hb
  linarith only [hb, (div_lt_iff₀ sp).mp hi,
    mul_le_mul_of_nonneg_left (bd N hN).le (cumul_nonneg hz.p_nonneg N)]

/-- No exponential moment is possible beyond the critical point.
The ratio must then exceed every smaller threshold infinitely often. -/
theorem frequent_first {l : ℝ} (hl : 0 < l) (hf : HasSum f (1-l))
    (hr : ∀ z : ℝ, 1 < z → ¬ Summable (reweight z p))
    {c : ℝ} (hc : c < l^2) :
    ∃ᶠ n in atTop, 0 < p n ∧ c < f n / p n := by
  intro he
  have lt := max_lt hc (sq_pos_of_pos hl)
  have t : ∀ᶠ n in atTop, f n ≤ max c 0 * p n := by
    filter_upwards [he] with n hn
    rcases (h.p_nonneg n).eq_or_lt with e | u
    · simpa [← e] using h.first_le n
    · exact ((div_le_iff₀ u).mp (not_lt.mp fun v => hn ⟨u,v⟩)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) u.le)
  obtain ⟨z,hz,hs⟩ := h.radius_extension hl hf (le_max_right c 0) lt t
  exact hr z hz hs

/-- A one-sided condition on fixed shifts of the first-return sequence is
enough. The two shifts in the rectangle need only be admissible times. -/
theorem fixed_rectangle (m : ℕ) {r : ℝ}
    (hs : ∀ i j, 0 < p i → 0 < p j →
      ∀ᶠ n in atTop, r * f n ≤ f (n-i-j)) :
    ∀ᶠ n in atTop, cumul p m ^ 2 * (r * f n) ≤ p n := by
  have aux : ∀ᶠ n in atTop, ∀ i ∈ range (m+1), ∀ j ∈ range (m+1),
      p i * (p j * (r*f n)) ≤ p i * (p j * f (n-i-j)) := by
    refine (eventually_all_finset _).2 fun i _ => (eventually_all_finset _).2 fun j _ => ?_
    rcases (h.p_nonneg i).eq_or_lt with hi | hi
    · simp [←hi]
    rcases (h.p_nonneg j).eq_or_lt with hj | hj
    · simp [←hj]
    filter_upwards [hs i j hi hj] with n hn
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hj.le) hi.le
  filter_upwards [aux, eventually_gt_atTop (2*m)] with n hn hm
  apply le_trans _ ((le_add_of_nonneg_right
    (conv_nonneg (h.entry_nonneg m) (beyond_nonneg h.p_nonneg m) n)).trans_eq
    (h.bridge_split (show m < n by omega)))
  rw [bridge_rectangle hm, sq, mul_assoc]
  unfold cumul
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun j hj => hn i hi j hj

/-- The upper limit on the support of p, including periodic renewals.
Only the lower estimate depends on the convergence radius. -/
theorem critical_limsup {l : ℝ} (hl : 0 < l) (hf : HasSum f (1-l))
    (hr : ∀ z : ℝ, 1 < z → ¬ Summable (reweight z p))
    (hs : ∀ i j, 0 < p i → 0 < p j → ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ n in atTop, r * f n ≤ f (n-i-j)) :
    limsup (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n}) = l^2 := by
  haveI : (atTop ⊓ principal {n | 0 < p n}).NeBot := frequently_iff_neBot.mp
    ((h.frequent_first hl hf hr (sq_pos_of_pos hl)).mono fun _ hn => hn.1)
  have lower := isCoboundedUnder_le_of_le (atTop ⊓ principal {n | 0 < p n})
    (fun n => div_nonneg (h.f_nonneg n) (h.p_nonneg n))
  have upper : IsBoundedUnder (· ≤ ·) (atTop ⊓ principal {n | 0 < p n})
      (fun n => f n / p n) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun n hn => (div_le_one hn).mpr (h.first_le n)
  refine le_antisymm ((limsup_le_iff lower upper).mpr ?_)
    ((le_limsup_iff lower upper).mpr fun _ hc =>
      frequently_inf_principal.mpr (h.frequent_first hl hf hr hc))
  intro y hy
  have hp : HasSum p (1/l) := by simpa using h.green_sum hf (by linarith)
  have q : 1 < y * (1/l)^2 := by
    rw [div_pow, one_pow, ← div_eq_mul_one_div]
    exact (one_lt_div (sq_pos_of_pos hl)).mpr hy
  obtain ⟨m,hm⟩ := ((((cumul_limit hp).pow 2).const_mul y).eventually_const_lt q).exists
  have pos : 0 < y * cumul p m ^ 2 := zero_lt_one.trans hm
  obtain ⟨r,hr₀,hr₁⟩ := exists_between ((div_lt_one pos).mpr hm)
  have rpos := (div_pos zero_lt_one pos).trans hr₀
  have t := h.fixed_rectangle m (fun i j hi hj => hs i j hi hj r rpos hr₁)
  apply eventually_inf_principal.mpr
  filter_upwards [t] with n hn hn'
  change 0 < p n at hn'
  apply (div_lt_iff₀ hn').mpr
  by_contra! he
  have u := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg (cumul p m)) rpos.le)
  have v := mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp hr₀) hn'
  linarith only [hn,u,v]

end Renewal
end RandomWalks
