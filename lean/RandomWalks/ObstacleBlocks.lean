import RandomWalks.ObstacleDifference

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {v r θ : ℝ}

/-- Interpolating the decreasing bound h(n) and the uniform bound k^-r
gives geometric decay on every block starting at n. -/
lemma interpolate {n : ℕ} (hn : 0 < n) (ht : 0 < θ) (hu : θ < 1)
    (hr : 1 < r*(1-θ)) (hh : ∀ k, n ≤ k → evenPart A.p k ≤ (k:ℝ)^(-r)) (j : ℕ) :
    let k := 2^j*n
    (k:ℝ)*evenPart A.p k ≤ evenPart A.p n ^ θ * ((2:ℝ)^(1-r*(1-θ)))^j := by
  let k := 2^j*n
  have hk : n ≤ k := Nat.le_mul_of_pos_left n (by positivity)
  have hw : 0 < (k:ℝ) := by exact_mod_cast hn.trans_le hk
  have hp : 0 ≤ evenPart A.p k := A.ret _
  have he : evenPart A.p k ≤ (evenPart A.p n)^θ * ((k:ℝ)^(-r))^(1-θ) := by
    have hx := rpow_le_rpow hp (A.even_antitone hk) ht.le
    have hy := rpow_le_rpow hp (hh k hk) (sub_nonneg.mpr hu.le)
    have hz := mul_le_mul hx hy (rpow_nonneg hp _)
      (rpow_nonneg (hp.trans (A.even_antitone hk)) _)
    rw [←rpow_add' hp (by linarith),add_sub_cancel,Real.rpow_one] at hz
    exact hz
  have hq : (2:ℝ)^j ≤ k := by
    exact_mod_cast (show 2^j ≤ k by unfold k; exact Nat.le_mul_of_pos_right _ hn)
  have hm := rpow_le_rpow_of_nonpos (show 0 < (2:ℝ)^j by positivity) hq
    (sub_nonpos.mpr hr.le)
  change (k:ℝ)*evenPart A.p k ≤ _
  apply (mul_le_mul_of_nonneg_left he hw.le).trans
  rw [mul_left_comm,←rpow_mul hw.le]
  rw [←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hm
  rw [←rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (hp.trans (A.even_antitone hk)) _)
  rw [mul_comm,←rpow_add_one hw.ne']
  convert hm using 1 <;> ring_nf

lemma cost_blocks (hv : 0 < v) {n : ℕ} (hn : 0 < n)
    (ht : 0 < θ) (hu : θ < 1) (hr : 1 < r*(1-θ))
    (hh : ∀ k, n ≤ k → evenPart A.p k ≤ (k:ℝ)^(-r)) (hs : Summable A.p) :
    A.T (2*v) ≤ 2*n + 2*√(v*A.T (2*v))*√(evenPart A.p n ^ θ) /
      (1-√((2:ℝ)^(1-r*(1-θ)))) := by
  let q := √((2:ℝ)^(1-r*(1-θ)))
  have hq : q < 1 := by
    unfold q
    rw [Real.sqrt_lt (by positivity) (by norm_num),one_pow]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let B := 2*√(v*A.T (2*v))*√(evenPart A.p n ^ θ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hi (j : ℕ) : ⟪(A.P^n) A.f,A.g v⟫ ≤ B/(1-q) * (1-q^j) +
      ⟪(A.P^(2^j*n)) A.f,A.g v⟫ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz := Real.sqrt_le_sqrt (A.interpolate hn ht hu hr hh j)
      have hp : 0 ≤ evenPart A.p n := A.ret _
      have he : √(((2:ℝ)^(1-r*(1-θ)))^j) = q^j := by
        unfold q
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [sq_sqrt (by positivity),←pow_mul,mul_comm j,pow_mul,sq_sqrt (by positivity)]
      rw [sqrt_mul (rpow_nonneg hp _),he] at hz
      have hb := (A.block hv (2^j*n)).trans
        (mul_le_mul_of_nonneg_left hz (by positivity))
      change _ ≤ _ * (_ * q^j) at hb
      rw [←mul_assoc (2*√(v*A.T (2*v)))] at hb
      change _ ≤ B*q^j at hb
      have he : B/(1-q)*(1-q^(j+1)) = B/(1-q)*(1-q^j)+B*q^j := by
        rw [pow_succ]
        have := sub_pos.mpr hq
        field_simp
        ring
      rw [he,pow_succ' (2:ℕ),mul_assoc (2:ℕ)]
      linarith only [ih,hb]
  have ht' : Tendsto (fun j : ℕ => 2*(2^j*n)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ)<2))
    exact fun j => (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hl : Tendsto (fun j : ℕ => ‖(A.P^(2^j*n)) A.f‖) atTop (𝓝 0) := by
    have hz := (hs.tendsto_atTop_zero.comp ht').sqrt
    change Tendsto (fun j : ℕ => √(evenPart A.p (2^j*n))) atTop (𝓝 (√0)) at hz
    simpa [A.even_norm] using hz
  have hl' := (tendsto_const_nhds (x := B/(1-q))).add (hl.mul_const ‖A.g v‖)
  have hlim : ⟪(A.P^n) A.f,A.g v⟫ ≤ B/(1-q) := by
    have hw (j : ℕ) : ⟪(A.P^n) A.f,A.g v⟫ ≤ B/(1-q)+‖(A.P^(2^j*n)) A.f‖ * ‖A.g v‖ := by
      apply (hi j).trans
      apply add_le_add _ (real_inner_le_norm _ _)
      have hq' : 0 ≤ q := by unfold q; positivity
      exact mul_le_of_le_one_right (div_nonneg hB (sub_nonneg.mpr hq.le))
        (sub_le_self _ (pow_nonneg hq' _))
    simpa using ge_of_tendsto hl' (Eventually.of_forall hw)
  exact (A.difference_cost hv n).trans (add_le_add le_rfl hlim)

end RandomWalks.Dimension.Obstacle
