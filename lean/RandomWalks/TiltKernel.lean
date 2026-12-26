import RandomWalks.TiltRecord
import RandomWalks.SpectralReturn
import RandomWalks.Critical

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

/-! Scalar moments of a positive contraction and the exponential tilt
of a column. The convergence radius is proved by finite Rayleigh tests,
without using a spectral measure. -/

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {Q : E →L[ℝ] E} {o : V}

def moment (Q : E →L[ℝ] E) (v : E) (n : ℕ) : ℝ := ⟪v,(Q^n) v⟫

lemma moment_zero (v : E) : moment Q v 0 = ‖v‖^2 := by
  rw [moment, pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]

lemma moment_step (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫)
    (v : E) (r : ℝ) (n : ℕ) :
    2*r*moment Q v (n+1) - r^2 * moment Q v n ≤ moment Q v (n+2) := by
  have t := positive_pow hQ hp n (Q v - r • v)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, ← ContinuousLinearMap.mul_apply, ← pow_succ,
    hQ.apply_clm, hQ.apply_clm, ← ContinuousLinearMap.mul_apply, ← pow_succ',
    ← ContinuousLinearMap.mul_apply, ← pow_succ'] at t
  unfold moment
  linarith only [t]

lemma moment_geometric (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫)
    (v : E) {r : ℝ} (hr : 0 ≤ r) (hv : r * ‖v‖^2 ≤ ⟪v,Q v⟫) (n : ℕ) :
    r^n * ‖v‖^2 ≤ moment Q v n := by
  have u (i : ℕ) : r * moment Q v i ≤ moment Q v (i+1) := by
    induction i with
    | zero => rw [moment_zero, zero_add, moment, pow_one]; exact hv
    | succ i ih =>
      linarith only [moment_step hQ hp v r i, mul_le_mul_of_nonneg_left ih hr]
  induction n with
  | zero => simp [moment_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr).trans (u n)

theorem moment_profile (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫)
    (h1 : ‖Q‖ = 1) {v : E} (hv : 0 < ⟪v,Q v⟫) : Tilt.Moments (moment Q v) := by
  have h0 : 0 < ‖v‖^2 := hv.trans_le (by simpa using form_le h1 1 v)
  have pos (i : ℕ) : 0 < moment Q v i :=
    (mul_pos (pow_pos (div_pos hv h0) i) h0).trans_le
      (moment_geometric hQ hp v (div_pos hv h0).le (le_of_eq (div_mul_cancel₀ _ h0.ne')) i)
  refine ⟨pos, antitone hQ hp h1 v, antitone_nat_of_succ_le ?_⟩
  intro n
  apply log_le_log (div_pos (pos _) (pos _))
  rw [div_le_div_iff₀ (pos _) (pos _)]
  have t := moment_step hQ hp v (moment Q v (n+1) / moment Q v n) n
  have pp := pos n
  field_simp at t
  linarith only [t]

lemma common_diagonal (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (ht : Transitive e Q o) (n : ℕ) (x : V) : entry e (Q^n) x x = moment Q (e o) n := by
  obtain ⟨g,rfl,hg⟩ := ht x
  exact preserve_pow he hb g hg n o o

lemma entry_le_diagonal (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫)
    (hd : ∀ i x, entry e (Q^i) x x = moment Q (e o) i) (i : ℕ) (x y : V) :
    |entry e (Q^i) x y| ≤ moment Q (e o) i := by
  have u := positive_pow hQ hp i (e x - e y)
  have v := positive_pow hQ hp i (e x + e y)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at u v
  have hx := hd i x
  have hy := hd i y
  have hs := symm_entry (e := e) hQ i x y
  unfold entry at *
  exact abs_le.mpr ⟨by linarith only [v,hx,hy,hs], by linarith only [u,hx,hy,hs]⟩

/-- For each r below the norm, a finite test yields the same constant
in an exponential lower bound for every power on the diagonal. -/
theorem diagonal_geometric (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (ht : Transitive e Q o) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, r^n ≤ C * moment Q (e o) n := by
  obtain ⟨T,u,hu,hv⟩ := top_finite he hb hQ hp h1 r hr'
  let v := ∑ i ∈ T, u i • e i
  have hnorm : ‖v‖^2 = 1 := (finite_norm he u T).trans hu
  have hform : r * ‖v‖^2 ≤ ⟪v,Q v⟫ := by
    rw [hnorm, mul_one, show v = ∑ i ∈ T, u i • e i from rfl, finite_form]
    exact hv
  refine ⟨(∑ i ∈ T, |u i|)^2, sq_nonneg _, fun n => ?_⟩
  have low := moment_geometric hQ hp v hr hform n
  rw [hnorm, mul_one, moment, show v = ∑ i ∈ T, u i • e i from rfl, finite_form] at low
  apply low.trans
  rw [sq, mul_assoc, sum_mul, sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro y _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, mul_comm (|u y|)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (entry_le_diagonal hQ hp (common_diagonal he hb ht) n x y) (abs_nonneg _)) (abs_nonneg _)

variable (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (ht : Transitive e Q o)
include he hb hQ hp h1 ht

theorem diagonal_profile : Tilt.Moments (moment Q (e o)) := by
  obtain ⟨C,hC,hl⟩ := diagonal_geometric he hb hQ hp h1 ht
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have u := hl 1
  rw [pow_one, moment, pow_one] at u
  apply moment_profile hQ hp h1
  by_contra! bad
  linarith only [u, mul_nonpos_of_nonneg_of_nonpos hC bad]

theorem diagonal_radius (z : ℝ) (hz : 1 < z) :
    ¬ Summable (reweight z (moment Q (e o))) := by
  have h0 : 0 < z := zero_lt_one.trans hz
  obtain ⟨C,_,hl⟩ := diagonal_geometric he hb hQ hp h1 ht (inv_nonneg.mpr h0.le)
    ((inv_lt_one₀ h0).mpr hz)
  intro hs
  have lim := hs.tendsto_atTop_zero.const_mul C
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (show C*0 < 1 by simp)).exists
  unfold reweight at hn
  have h := mul_le_mul_of_nonneg_right (hl n) (pow_nonneg h0.le n)
  rw [inv_pow, inv_mul_cancel₀ (pow_pos h0 n).ne'] at h
  linarith only [hn,h]

theorem diagonal_slope : Tendsto (Tilt.d (moment Q (e o))) atTop (𝓝 0) := by
  have hm := diagonal_profile he hb hQ hp h1 ht
  refine tendsto_order.mpr ⟨fun t ht' => Eventually.of_forall
    (fun n => ht'.trans_le (Tilt.d_nonneg hm n)), ?_⟩
  intro t ht'
  obtain ⟨C,_,hl⟩ := diagonal_geometric he hb hQ hp h1 ht (exp_pos (-t/2)).le
    (exp_lt_one_iff.mpr (by linarith))
  have cp : 0 < C := by
    have u := hl 0
    rw [pow_zero] at u
    exact pos_of_mul_pos_left (zero_lt_one.trans_le u) (hm.pos _).le
  have h0 : moment Q (e o) 0 = 1 := by simp [moment_zero, he.norm_eq_one]
  obtain ⟨N,hN⟩ := exists_nat_gt (2*log C/t)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlt := (div_lt_iff₀ ht').mp (hN.trans_le (Nat.cast_le.mpr hn))
  have h := log_le_log (pow_pos (exp_pos _) _) (hl n)
  rw [log_pow, log_exp, log_mul cp.ne' (hm.pos _).ne'] at h
  have u := (Tilt.secant hm (Nat.zero_le n)).1
  rw [h0, log_one, Nat.cast_zero] at u
  by_contra! bad
  linarith only [h,u,hlt,mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg n)]

omit hp h1 in
theorem normalized_even (h0 : 0 < ‖Q‖) :
    let a := fun i : ℕ => entry e (Q^(2*i)) o o / ‖Q‖^(2*i)
    Tilt.Moments a ∧ Tendsto (Tilt.d a) atTop (𝓝 0) ∧
    ∀ z : ℝ, 1 < z → ¬ Summable (reweight z a) := by
  have hs : Transitive e (square Q) o := by
    intro x
    obtain ⟨g,hg,htg⟩ := ht x
    refine ⟨g,hg,fun y z => ?_⟩
    rw [square_entry, square_entry, preserve_pow he hb g htg]
  have eq : moment (square Q) (e o) =
      fun i : ℕ => entry e (Q^(2*i)) o o / ‖Q‖^(2*i) :=
    funext fun i => square_power i o o
  have ha := diagonal_profile he hb (square_symm hQ) (square_positive hQ) (square_norm hQ h0) hs
  have hd := diagonal_slope he hb (square_symm hQ) (square_positive hQ) (square_norm hQ h0) hs
  have hr := diagonal_radius he hb (square_symm hQ) (square_positive hQ) (square_norm hQ h0) hs
  rw [eq] at ha hd hr
  exact ⟨ha,hd,hr⟩

end HilbertKernel
end RandomWalks
