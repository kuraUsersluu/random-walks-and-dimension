import RandomWalks.ObstacleRegion

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {d : ℝ}

theorem zero_growth (hg : A.Growth 0) (hpos : ∀ᶠ n in atTop, 0 < evenPart A.p n)
    (hd : d < 4) :
    ∀ᶠ n : ℕ in atTop, d < -2*log (evenPart A.p n)/log n :=
  A.subcritical_eventual hg hpos (by norm_num) (by linarith)

theorem zero_region (hg : A.Growth 0) {a b : ℝ} (hab : HalfDimensions A.p a b) :
    2 ≤ a ∧ a ≤ b := by
  refine ⟨?_,hab.ordered⟩
  by_contra! ht
  obtain ⟨x,hx,hy⟩ := exists_between ht
  obtain ⟨n,hn,hm⟩ := ((hab.nearLow x hx).and_eventually
    (A.zero_growth hg hab.pos (show 2*x < 4 by linarith))).exists
  exact not_lt.mpr hn.le hm

def Superpolynomial : Prop :=
  Tendsto (fun v : ℝ => log (A.T v)/log v) atTop atTop

lemma large_cost (hg : A.Superpolynomial) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ) ≤ A.T ((n:ℝ)^a) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [(hg.comp ht).eventually (eventually_gt_atTop (2/a)),
    eventually_ge_atTop 4] with n h hn
  have hx : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hz := log_pos (show (1:ℝ) < n by linarith)
  change 2/a < log (A.T ((n:ℝ)^a))/log ((n:ℝ)^a) at h
  rw [log_rpow hp,lt_div_iff₀ (by positivity)] at h
  field_simp at h
  have hu : 0 < A.T ((n:ℝ)^a) := by
    refine (A.cost _ (by positivity)).lt_of_ne ?_
    intro he
    rw [←he,log_zero] at h
    linarith
  rw [←log_le_log_iff (by positivity) hu,log_mul (by norm_num) hp.ne']
  linarith only [h,log_le_log (by norm_num : (0:ℝ)<4) hx]

lemma superpolynomial_upper (hg : A.Superpolynomial) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 0 < evenPart A.p n ∧ -2*log (evenPart A.p n)/log n < d := by
  let a := d/8
  have ha : 0 < a := by unfold a; positivity
  let C := 4*(1+‖A.f‖^2)
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun n : ℕ => 2*log C / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  filter_upwards [A.large_cost hg ha,ht.eventually_lt_const (show 0 < d/2 by positivity),
    eventually_ge_atTop 2] with n h hl hn
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp : (0:ℝ) < n := by linarith
  let v := (n:ℝ)^a
  have hv : 0 < v := by unfold v; positivity
  have hz : 0 < A.T v := lt_of_lt_of_le (by positivity) h
  have he : 0 ≤ evenPart A.p n := A.ret _
  have hq : 1 ≤ C*v^2*evenPart A.p n := by
    apply le_of_mul_le_mul_right _ hz
    rw [one_mul]
    apply (A.lower hv n h).trans
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (A.norm_bound hv) (sq_nonneg v)) he
    unfold C
    linarith only [hs,show 0 ≤ v^2*evenPart A.p n*A.T v by positivity]
  have hh := pos_of_mul_pos_right (zero_lt_one.trans_le hq) (by positivity)
  have hu := log_le_log zero_lt_one hq
  rw [log_one,log_mul (by positivity) hh.ne',log_mul hc.ne' (by positivity),log_pow] at hu
  unfold v at hu
  rw [log_rpow hp] at hu
  norm_num at hu
  unfold a at hu
  refine ⟨hh,(div_lt_iff₀ (log_pos hx)).mpr ?_⟩
  linarith only [hu,(div_lt_iff₀ (log_pos hx)).mp hl]

theorem infinite_growth (hg : A.Superpolynomial) : Spectral A.p 0 := by
  have hpos := (A.superpolynomial_upper hg zero_lt_one).mono fun _ t => t.1
  refine ⟨hpos,tendsto_order.2 ⟨?_,fun _ hd =>
    (A.superpolynomial_upper hg hd).mono fun _ t => t.2⟩⟩
  intro d hd
  let C := 1+evenPart A.p 0
  have hx : 0 ≤ evenPart A.p 0 := A.ret _
  have ht : Tendsto (fun n : ℕ => -2*log C / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_scale
  filter_upwards [ht.eventually_const_lt hd,hpos,eventually_ge_atTop 2] with n h hn he
  have hz : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply h.trans_le
  apply div_le_div_of_nonneg_right _ (log_pos hz).le
  have hm : evenPart A.p n ≤ C := (A.even_antitone (Nat.zero_le n)).trans
    (le_add_of_nonneg_left zero_le_one)
  linarith only [log_le_log hn hm]

end RandomWalks.Dimension.Obstacle
