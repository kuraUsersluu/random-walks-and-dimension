import RandomWalks.ObstacleWindow

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {c K : ℝ}

lemma log_bound (hk : 0 < K) (ht : ∀ᶠ x : ℝ in atTop, A.T x ≤ K*x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in atTop, A.U v ≤ C*log v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and ht)
  have hn := (hN N le_rfl).1
  have hp := zero_lt_one.trans_le hn
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hu := A.U_nonneg hp
  refine ⟨A.U N+3*K+3*K/log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with v hv hl
  have hw := A.U_log hp hv (fun x hx => (hN x hx).2) hk
  have hz := div_nonneg (log_nonneg hn) h2.le
  rw [sub_div] at hw
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc (3*K)]
  linarith only [hw,mul_nonneg hk.le hz,
    le_mul_of_one_le_right (show 0 ≤ A.U N+3*K by positivity) hl]

lemma near_scale : Tendsto (fun n : ℕ => (n:ℝ)/log n) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  let M := max 1 b
  have hm : 1 ≤ M := le_max_left _ _
  have hp : 0 < M := zero_lt_one.trans_le hm
  filter_upwards [log_smaller.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    log_scale.eventually (eventually_ge_atTop (2*log M)),eventually_ge_atTop 2] with n h t he
  have hx : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hz : (0:ℝ) < n := by linarith
  have hq := log_pos hx
  apply le_trans (show b ≤ M from le_max_right _ _)
  rw [←log_le_log_iff hp (by positivity),log_div hz.ne' hq.ne']
  linarith only [t,(div_lt_iff₀ hq).mp h]

theorem linear_upper (hk : 0 < K) (ht : ∀ᶠ x : ℝ in atTop, A.T x ≤ K*x) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*evenPart A.p n ≤ D*log (log n) := by
  obtain ⟨C,hC,h⟩ := A.log_bound hk ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨18*K+12+9*C*K+18*K/log 2,by positivity,?_⟩
  filter_upwards [near_scale.eventually (eventually_ge_atTop N),near_scale.eventually h,
    log_scale.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp log_scale).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with n hn hu hl he hi
  change 1 ≤ log (log n) at he
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hz := zero_lt_one.trans_le hl
  let w := (n:ℝ)/log n
  have hw : 0 < w := by unfold w; positivity
  have hm : w ≤ n := div_le_self hx.le hl
  have hs := A.U_log hw hm (fun x t => hN x (hn.trans t)) hk
  have hv : log n-log w = log (log n) := by
    unfold w
    rw [log_div hx.ne' hz.ne']
    ring
  rw [hv] at hs
  have ht' : A.U w*A.T w ≤ C*K*n := by
    have hc := hu.trans (mul_le_mul_of_nonneg_left (log_le_log hw hm) hC.le)
    apply (mul_le_mul hc (hN w hn) (A.cost w hw) (by positivity)).trans
    unfold w
    exact le_of_eq (by field_simp)
  have hy : 9*A.U w*A.T w/n ≤ 9*C*K := by
    rw [div_le_iff₀ hx]
    linarith only [ht']
  have ht'' := A.window hx hw n hi
  rw [mul_div_cancel_right₀ _ hx.ne'] at ht''
  have hb := le_mul_of_one_le_right
    (show 0 ≤ 18*K+12+9*C*K by positivity) he
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc (18*K)]
  linarith only [ht'',hs,hy,hb]

theorem linear_lower (hc : 0 < c) (hk : 0 < K)
    (ht : ∀ᶠ x : ℝ in atTop, c*x ≤ A.T x ∧ A.T x ≤ K*x) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      D ≤ (n:ℝ)*log n*evenPart A.p n := by
  obtain ⟨C,hC,h⟩ := A.log_bound hk (ht.mono fun _ t => t.2)
  let b := 4/c
  have hb : 0 < b := by unfold b; positivity
  have hx : Tendsto (fun n : ℕ => b*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  refine ⟨1/(2*b^2*C),by positivity,?_⟩
  filter_upwards [hx.eventually ht,hx.eventually h,log_scale.eventually (eventually_ge_atTop (log b)),
      eventually_ge_atTop 2] with n hn hu hl hi
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 4*(n:ℝ) ≤ A.T (b*n) := by
    apply le_trans _ hn.1
    unfold b
    exact le_of_eq (by field_simp)
  have hw := A.lower (by positivity : 0 < b*n) n he
  rw [log_mul hb.ne' hp.ne'] at hu
  have hz : A.U (b*n) ≤ C*(2*log n) := hu.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hl]) hC.le)
  have hs : 0 ≤ evenPart A.p n := A.ret _
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,hw,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (sq_nonneg (b*n))) hs]

end RandomWalks.Dimension.Obstacle
