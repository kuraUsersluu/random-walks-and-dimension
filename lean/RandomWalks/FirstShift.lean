import RandomWalks.KilledRenewal
import RandomWalks.CriticalMass

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Killed

/-! Even and odd moments of a killed contraction. The ratio argument
uses propagation of a one-step inequality and excludes exponential decay
by the radius of the first-return series. -/

open HilbertKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : E →L[ℝ] E} {v : E} {f : Seq}

lemma even_norm (hk : K.IsSymmetric) (v : E) (n : ℕ) :
    moment K v (2*n) = ‖(K^n) v‖^2 := by
  rw [moment, two_mul, pow_add, ContinuousLinearMap.mul_apply,
    ← (symm_pow hk n).apply_clm, real_inner_self_eq_norm_sq]

lemma odd_form (hk : K.IsSymmetric) (v : E) (n : ℕ) :
    moment K v (2*n+1) = ⟪(K^n) v,K ((K^n) v)⟫ := by
  rw [moment, show 2*n+1 = n+(1+n) by omega, pow_add, pow_add, pow_one,
    ContinuousLinearMap.mul_apply, ← (symm_pow hk n).apply_clm, ContinuousLinearMap.mul_apply]

lemma even_step (hk : K.IsSymmetric) (v : E) (n : ℕ) (r : ℝ) :
    2*r*moment K v (2*(n+1)) - r^2*moment K v (2*n) ≤ moment K v (2*(n+2)) := by
  have hp (x : E) : 0 ≤ ⟪x,(K^2) x⟫ := by
    rw [pow_two, ContinuousLinearMap.mul_apply, ← hk.apply_clm]
    exact real_inner_self_nonneg
  simpa only [moment,← pow_mul] using moment_step (symm_pow hk 2) hp v r n

/-- Quantitative version of the spectral gap needed at the negative edge. -/
def Gap (K : E →L[ℝ] E) (c : ℝ) : Prop :=
  ∀ x, (c-1)*‖x‖^2 ≤ ⟪x,K x⟫

lemma gap_loss (hk : K.IsSymmetric) (hc : ∀ x, ‖K x‖ ≤ ‖x‖)
    {c : ℝ} (hg : Gap K c) (hc' : c ≤ 1) (x : E) :
    c * (‖x‖^2 - ⟪x,K x⟫) ≤ ‖x‖^2 - ‖K x‖^2 := by
  have hi (y : E) : ⟪y,K y⟫ ≤ ‖y‖^2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hc y)
      (norm_nonneg y)).trans_eq (sq _).symm)
  have t := hg (x-K x)
  rw [norm_sub_sq_real, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← hk.apply_clm x (K x), real_inner_self_eq_norm_sq] at t
  have u := hi (K x + (1-c) • x)
  rw [norm_add_sq_real, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    ← hk.apply_clm x (K x), real_inner_self_eq_norm_sq, real_inner_comm x (K x),
    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc')] at u
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2-c)).mp
  linarith only [t,u]

variable (hk : K.IsSymmetric) (hc : ∀ x, ‖K x‖ ≤ ‖x‖)
  (hf : ∀ n, 0 ≤ f n) (hm : ∀ n, f (n+2) = moment K v n)
  (hr : ∀ z : ℝ, 1 < z → ¬ Summable (reweight z f))

include hk hc hm

theorem odd_upper (n : ℕ) : f (2*n+1+2) ≤ f (2*n+2) := by
  rw [hm, hm, odd_form hk, even_norm hk]
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)).trans_eq (sq _).symm)

theorem even_mono : Antitone (fun n => f (2*n+2)) := by
  apply antitone_nat_of_succ_le
  intro n
  dsimp only
  rw [hm, hm, even_norm hk, even_norm hk, pow_succ' K, ContinuousLinearMap.mul_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc _) 2

include hf hr

theorem even_ratio {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f (2*n+2) ≤ f (2*(n+1)+2) := by
  have hex : ∃ n, r * f (2*n+2) ≤ f (2*(n+1)+2) := by
    by_contra! bad
    have h (n : ℕ) : f (2*n+2) ≤ r^n * f 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact (bad n).le.trans (mul_le_mul_of_nonneg_left ih h0.le)
    obtain ⟨t,ht,ht'⟩ := exists_between ((lt_inv_comm₀ zero_lt_one h0).mpr (by simpa using h1))
    let z := √t
    have z1 : 1 < z := by
      unfold z
      exact (Real.lt_sqrt zero_le_one).mpr (by simpa using ht)
    have hz := zero_lt_one.trans z1
    have s : r*z^2 < 1 := by
      rw [mul_comm,← lt_div_iff₀ h0,one_div,show z^2 = t from Real.sq_sqrt (zero_lt_one.trans ht).le]
      exact ht'
    have g := summable_geometric_of_lt_one (by positivity) s
    apply hr z z1
    apply (summable_nat_add_iff 2).mp
    apply Summable.even_add_odd
    · refine Summable.of_nonneg_of_le
        (fun i => mul_nonneg (hf _) (pow_pos hz _).le) ?_ (g.mul_right (f 2*z^2))
      intro i
      unfold reweight
      rw [mul_pow, ← pow_mul, pow_add]
      linarith only [mul_le_mul_of_nonneg_right (h i) (mul_pos (pow_pos hz (2*i)) (pow_pos hz 2)).le]
    · refine Summable.of_nonneg_of_le
        (fun i => mul_nonneg (hf _) (pow_pos hz _).le) ?_ (g.mul_right (f 2*z^3))
      intro i
      unfold reweight
      rw [mul_pow, ← pow_mul, show 2*i+1+2 = 2*i+3 by omega, pow_add]
      have a := (odd_upper hk hc hm i).trans (h i)
      rw [show 2*i+1+2 = 2*i+3 by omega] at a
      linarith only [mul_le_mul_of_nonneg_right a (mul_pos (pow_pos hz (2*i)) (pow_pos hz 3)).le]
  obtain ⟨m,hmm⟩ := hex
  filter_upwards [eventually_ge_atTop m] with n hn
  induction n, hn using Nat.le_induction with
  | base => exact hmm
  | succ n _ ih =>
    have t := even_step hk v n r
    rw [hm,hm] at ih ⊢
    linarith only [t,mul_le_mul_of_nonneg_left ih h0.le]

theorem odd_lower {c : ℝ} (hg : Gap K c) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f (2*n+2) ≤ f (2*n+1+2) := by
  have a := mul_pos hc0 (sub_pos.mpr h1)
  have b := mul_le_mul_of_nonneg_right hc1 (sub_pos.mpr h1).le
  filter_upwards [even_ratio hk hc hf hm hr (r := 1-c*(1-r)) (by linarith)
    (by linarith)] with n hn
  have t := gap_loss hk hc hg hc1 ((K^n) v)
  rw [hm,hm,even_norm hk,even_norm hk,pow_succ' K,ContinuousLinearMap.mul_apply] at hn
  rw [hm,hm,even_norm hk,odd_form hk]
  apply (mul_le_mul_iff_right₀ hc0).mp
  linarith only [hn,t]

theorem one_shift {c : ℝ} (hg : Gap K c) (hc0 : 0 < c) (hc1 : c ≤ 1)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f n ≤ f (n-1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (odd_lower hk hc hf hm hr hg hc0 hc1 h0 h1)
  filter_upwards [eventually_ge_atTop (2*N+4)] with n hn
  obtain ⟨m,he⟩ := Nat.even_or_odd' n
  rcases he with he | he
  · have u := even_mono hk hc hm (show m-2 ≤ m-1 by omega)
    change f (2*(m-1)+2) ≤ f (2*(m-2)+2) at u
    rw [show n-1 = 2*(m-2)+1+2 by omega, show n = 2*(m-1)+2 by omega]
    exact (mul_le_mul_of_nonneg_left u h0.le).trans (hN _ (by omega))
  · have u := odd_upper hk hc hm (m-1)
    rw [show n-1 = 2*(m-1)+2 by omega, show n = 2*(m-1)+1+2 by omega]
    exact (mul_le_of_le_one_left (hf _) h1.le).trans u

omit hk hc hf hm hr in
theorem shift_iterate (hf' : ∀ n, 0 ≤ f n)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, r * f n ≤ f (n-1))
    (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f n ≤ f (n-k) := by
  induction k generalizing r with
  | zero =>
    exact Eventually.of_forall fun n => mul_le_of_le_one_left (hf' n) h1.le
  | succ k ih =>
    let t := (1+r)/2
    have tp : 0 < t := by unfold t; linarith
    have tl : t < 1 := by unfold t; linarith
    have rt : r ≤ t*t := by unfold t; nlinarith only [sq_nonneg (1-r)]
    filter_upwards [ih tp tl,(tendsto_sub_atTop_nat k).eventually (hs t tp tl)] with n h u
    change t * f (n-k) ≤ f (n-k-1) at u
    rw [← Nat.sub_sub]
    linarith only [u,mul_le_mul_of_nonneg_left h tp.le,mul_le_mul_of_nonneg_right rt (hf' n)]

omit hf hr in
theorem even_shift (hz : ∀ k, f (2*k+1) = 0) (i : ℕ) :
    ∀ᶠ n in atTop, f n ≤ f (n-2*i) := by
  filter_upwards [eventually_ge_atTop (2*i+2)] with n hn
  obtain ⟨m,he⟩ := Nat.even_or_odd' n
  rcases he with he | he
  · rw [show n-2*i = 2*(m-i-1)+2 by omega, show n = 2*(m-1)+2 by omega]
    exact even_mono hk hc hm (show m-i-1 ≤ m-1 by omega)
  · rw [show n-2*i = 2*(m-i)+1 by omega, he, hz, hz]

end Killed
end RandomWalks
