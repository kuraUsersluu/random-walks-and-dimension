import RandomWalks.Critical

open Filter Finset
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks

/-! An exact renewal criterion on the support of the ordinary return
coefficients. Fixed shifts are taken only at attainable times. -/

/-- Two-sided comparisons for every fixed admissible shift. -/
def FixedShift (p x : Seq) : Prop :=
  ∀ i, 0 < p i → ∀ r : ℝ, 0 < r → r < 1 →
    ∀ᶠ n in atTop, r*x n ≤ x (n-i) ∧ r*x (n-i) ≤ x n

/-- Conditional expected visits strictly between m and n−m.
The endpoint cut m is held fixed while the length n tends to infinity. -/
def SmallMiddle (p : Seq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    0 < p n → conv (beyond m p) (beyond m p) n ≤ ε*p n

theorem two_ends (a b : Seq) {m n : ℕ} (hm : 2*m < n) :
    conv a b n = conv (truncate m a) b n + conv (truncate m b) a n +
      conv (beyond m a) (beyond m b) n := by
  have e : conv (truncate m a) (truncate m b) n = 0 := by
    rw [conv_truncate (by omega : m ≤ n)]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [truncate, if_neg (by omega : ¬ n-i ≤ m), mul_zero]
  rw [beyond,beyond,sub_conv,conv_sub,conv_sub,conv_comm a (truncate m b)]
  simp only [Pi.sub_apply,e]
  ring

theorem fixed_end {p a x : Seq} (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, 0 < a i → 0 < p i)
    (h : FixedShift p x) (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ n in atTop,
      r*(cumul a m*x n) ≤ conv (truncate m a) x n ∧
      r*conv (truncate m a) x n ≤ cumul a m*x n := by
  have ht : ∀ᶠ n in atTop, ∀ i ∈ range (m+1),
      r*(a i*x n) ≤ a i*x (n-i) ∧ r*(a i*x (n-i)) ≤ a i*x n := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    rcases (ha i).eq_or_lt with hi | hi
    · simp [←hi]
    filter_upwards [h i (hs i hi) r hr hr'] with n hn
    rw [mul_left_comm, mul_left_comm r (a i)]
    exact ⟨mul_le_mul_of_nonneg_left hn.1 hi.le, mul_le_mul_of_nonneg_left hn.2 hi.le⟩
  filter_upwards [ht,eventually_ge_atTop m] with n hn hm
  rw [conv_truncate hm,cumul,sum_mul,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i hi => (hn i hi).1, sum_le_sum fun i hi => (hn i hi).2⟩

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

theorem middle_compare {m : ℕ} {t : ℝ} (ht : ∀ i, m < i → t*p i ≤ f i) (n : ℕ) :
    t*conv (beyond m p) (beyond m p) n ≤ conv (beyond m f) (beyond m p) n ∧
    conv (beyond m f) (beyond m p) n ≤ conv (beyond m p) (beyond m p) n := by
  have aux (i : ℕ) : t*beyond m p i ≤ beyond m f i ∧ beyond m f i ≤ beyond m p i := by
    rcases le_or_gt i m with hi | hi
    · simp only [beyond_zero hi,mul_zero,le_refl,and_self]
    · rw [beyond_eq hi,beyond_eq hi]
      exact ⟨ht i hi,h.first_le i⟩
  unfold conv
  rw [mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (aux i).1 (beyond_nonneg h.p_nonneg m _)
  · exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (aux i).2 (beyond_nonneg h.p_nonneg m _)

variable (sp : FixedShift p p) (sf : FixedShift p f)
include sp sf

/-- The renewal equality with both fixed ends and the exact remaining mass. -/
theorem ends_bounds (m : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ n in atTop,
      r*(cumul f m*p n + cumul p m*f n) + conv (beyond m f) (beyond m p) n ≤ p n ∧
      r*p n ≤ cumul f m*p n + cumul p m*f n + r*conv (beyond m f) (beyond m p) n := by
  filter_upwards [eventually_gt_atTop (2*m),
    fixed_end h.f_nonneg (fun i hi => hi.trans_le (h.first_le i)) sp m hr hr',
    fixed_end h.p_nonneg (fun _ hi => hi) sf m hr hr'] with n hn u v
  have t := h.coeff n (by omega)
  rw [two_ends _ _ hn] at t
  exact ⟨by linarith only [t,u.1,v.1], by linarith only [congrArg (r*·) t,u.2,v.2]⟩

variable {l : ℝ} (hl : 0 < l) (hf : HasSum f (1-l))
include hl hf

theorem limit_of_middle (hm : SmallMiddle p) :
    Tendsto (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n}) (𝓝 (l^2)) := by
  have hp : HasSum p (1/l) := by simpa using h.green_sum hf (by linarith)
  have eq : 1-l + (1/l)*l^2 = 1 := by field_simp; ring
  have lp := one_div_pos.mpr hl
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have t : 1-l+(1/l)*y < 1 := by
      linarith only [eq,mul_lt_mul_of_pos_left hy lp]
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt zero_lt_one t)
    obtain ⟨r0,ry⟩ := max_lt_iff.mp hr
    let ε := (r-(1-l+(1/l)*y))/2
    have e0 : 0 < ε := half_pos (sub_pos.mpr ry)
    obtain ⟨m,u⟩ := (hm ε e0).exists
    apply eventually_inf_principal.mpr
    filter_upwards [u,h.ends_bounds sp sf m r0 hr'] with n hn he pn
    change 0 < p n at pn
    have c := (h.middle_compare (m := m) (t := 0)
      (fun i _ => by rw [zero_mul]; exact h.f_nonneg i) n).2.trans (hn pn)
    have d := mul_le_of_le_one_left (conv_nonneg (beyond_nonneg h.f_nonneg m)
      (beyond_nonneg h.p_nonneg m) n) hr'.le
    have b : 1-l+(1/l)*y+ε < r := by unfold ε; linarith
    apply (lt_div_iff₀ pn).mpr
    apply (mul_lt_mul_iff_right₀ lp).mp
    linarith only [he.2,c,d,mul_lt_mul_of_pos_right b pn,
      mul_le_mul_of_nonneg_right (cumul_le h.f_nonneg hf m) pn.le,
      mul_le_mul_of_nonneg_right (cumul_le h.p_nonneg hp m) (h.f_nonneg n)]
  · intro y hy
    have t : 1 < 1-l+(1/l)*y := by
      linarith only [eq,mul_lt_mul_of_pos_left hy lp]
    have lim := (cumul_limit hf).add ((cumul_limit hp).mul_const y)
    obtain ⟨m,hu⟩ := (lim.eventually_const_lt t).exists
    have hu0 := zero_lt_one.trans hu
    obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_one hu0).mpr hu)
    have r0 := (div_pos zero_lt_one hu0).trans hr
    have v := (div_lt_iff₀ hu0).mp hr
    apply eventually_inf_principal.mpr
    filter_upwards [h.ends_bounds sp sf m r0 hr'] with n he pn
    change 0 < p n at pn
    apply (div_lt_iff₀ pn).mpr
    by_contra! bad
    have w := mul_le_mul_of_nonneg_left bad
      (mul_nonneg r0.le (cumul_nonneg h.p_nonneg m))
    linarith only [w,he.1,mul_lt_mul_of_pos_right v pn,
      conv_nonneg (beyond_nonneg h.f_nonneg m) (beyond_nonneg h.p_nonneg m) n]

theorem middle_of_limit
    (ht : Tendsto (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n}) (𝓝 (l^2))) :
    SmallMiddle p := by
  have hp : HasSum p (1/l) := by simpa using h.green_sum hf (by linarith)
  have eq : 1-l + (1/l)*l^2 = 1 := by field_simp; ring
  let c := l^2/2
  have cp := half_pos (sq_pos_of_pos hl)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_inf_principal.mp
    (ht.eventually_const_lt (half_lt_self (sq_pos_of_pos hl))))
  intro ε he
  obtain ⟨r,hr,hr'⟩ := exists_between
    (max_lt zero_lt_one (sub_lt_self 1 (mul_pos cp he)))
  obtain ⟨r0,ry⟩ := max_lt_iff.mp hr
  have lim := ((cumul_limit hf).add ((cumul_limit hp).mul_const (l^2))).const_mul r
  rw [eq,mul_one] at lim
  filter_upwards [eventually_ge_atTop N, lim.eventually_const_lt ry] with m hm hu
  have mid (i : ℕ) (hi : m < i) : c*p i ≤ f i := by
    rcases (h.p_nonneg i).eq_or_lt with q | q
    · rw [←q,mul_zero]; exact h.f_nonneg i
    · exact ((lt_div_iff₀ q).mp (hN i (by omega) q)).le
  have ll := ((ht.const_mul (cumul p m)).const_add (cumul f m)).const_mul r
  filter_upwards [h.ends_bounds sp sf m r0 hr',
    eventually_inf_principal.mp (ll.eventually_const_lt hu)] with n u v pn
  have w := mul_lt_mul_of_pos_right (v pn) pn
  change (1-c*ε)*p n < r*(cumul f m+cumul p m*(f n/p n))*p n at w
  rw [mul_assoc r,add_mul,mul_assoc (cumul p m),div_mul_cancel₀ _ pn.ne'] at w
  apply (mul_le_mul_iff_right₀ cp).mp
  have u' := (h.middle_compare mid n).1
  unfold c at w u'
  linarith only [w,u.1,u']

theorem limit_iff_middle :
    Tendsto (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n}) (𝓝 (l^2)) ↔
      SmallMiddle p :=
  ⟨h.middle_of_limit sp sf hl hf,h.limit_of_middle sp sf hl hf⟩

end Renewal
end RandomWalks
