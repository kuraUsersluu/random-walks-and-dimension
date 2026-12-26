import RandomWalks.TiltKernel

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

/-! A local estimate for a normalized column. The operator used in this
section can have norm greater than one. -/

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {Q : E →L[ℝ] E} {o : V} {v : E}
    {k n u : ℕ}

def tiltOp (Q : E →L[ℝ] E) (v : E) (j : ℕ) : E →L[ℝ] E :=
  exp (Tilt.d (moment Q v) j) • Q

def column (Q : E →L[ℝ] E) (v : E) (k : ℕ) : E :=
  (√(moment Q v (2*k)))⁻¹ • (Q^k) v

theorem tilted_entry (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫)
    (hd : ∀ i x, entry e (Q^i) x x = moment Q (e o) i)
    (j i : ℕ) (x y : V) :
    |entry e ((tiltOp Q (e o) j)^i) x y| ≤ Tilt.b (moment Q (e o)) j i := by
  have u := entry_le_diagonal hQ hp hd i x y
  rw [tiltOp, smul_pow, entry, ContinuousLinearMap.smul_apply, real_inner_smul_right,
    abs_mul, abs_of_pos (pow_pos (exp_pos _) _), Tilt.b, exp_nat_mul, mul_comm (moment _ _ _)]
  exact mul_le_mul_of_nonneg_left u (pow_pos (exp_pos _) _).le

lemma column_inner (hQ : Q.IsSymmetric) (k i : ℕ) :
    ⟪(Q^k) v,(Q^i) ((Q^k) v)⟫ = moment Q v (2*k+i) := by
  rw [(symm_pow hQ k).apply_clm, ← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply, ← pow_add, ← pow_add, moment,
    show k+i+k = 2*k+i by omega]

variable (hQ : Q.IsSymmetric) (h : Tilt.Moments (moment Q v))
include hQ h

theorem column_norm (k : ℕ) : ‖column Q v k‖^2 = 1 := by
  have t := column_inner (v := v) hQ k 0
  rw [add_zero, pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq] at t
  rw [column, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, sq_sqrt (h.pos _).le, t, inv_mul_cancel₀ (h.pos _).ne']

theorem tilted_inner (k i : ℕ) :
    ⟪column Q v k, ((tiltOp Q v (2*k))^i) (column Q v k)⟫ =
      Tilt.b (moment Q v) (2*k) (2*k+i) / Tilt.c (moment Q v) (2*k) := by
  rw [tiltOp, smul_pow, column, ContinuousLinearMap.smul_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, column_inner hQ,
    ← exp_nat_mul, Tilt.c, Tilt.b, Tilt.b, Nat.cast_add, add_mul, exp_add]
  have u := h.pos (2*k)
  have s := sqrt_pos.mpr u
  field_simp
  rw [sq_sqrt u.le, mul_comm]

theorem tilted_column (k i : ℕ) :
    ‖((tiltOp Q v (2*k))^i) (column Q v k)‖^2 =
      Tilt.b (moment Q v) (2*k) (2*k+2*i) / Tilt.c (moment Q v) (2*k) := by
  have hs : (tiltOp Q v (2*k)).IsSymmetric := by
    intro x y
    change ⟪tiltOp Q v (2*k) x,y⟫ = ⟪x,tiltOp Q v (2*k) y⟫
    rw [tiltOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, hQ.apply_clm]
  rw [← real_inner_self_eq_norm_sq, (symm_pow hs i).apply_clm,
    ← ContinuousLinearMap.mul_apply, ← pow_add, ← two_mul, tilted_inner hQ h]

/-- A finite-time estimate with the exact slope difference. -/
theorem column_shift (hu : 2*k+2*u ≤ n) :
    ‖((tiltOp Q v (2*k))^u) (column Q v k) - column Q v k‖^2 ≤
      exp (2*(u:ℝ)*(Tilt.d (moment Q v) (2*k) - Tilt.d (moment Q v) n)) - 1 := by
  have hi := Tilt.b_min h (2*k) (2*k+u)
  have hl := (one_le_div (Tilt.c_pos h (2*k))).mpr hi
  have t := Tilt.b_late h (Nat.le_add_right (2*k) (2*u)) hu
  rw [Nat.cast_add, add_sub_cancel_left, Nat.cast_mul, Nat.cast_ofNat] at t
  rw [mul_comm (Tilt.c _ _)] at t
  have hv := (div_le_iff₀ (Tilt.c_pos h (2*k))).mpr t
  rw [norm_sub_sq_real, column_norm hQ h, tilted_column hQ h, real_inner_comm, tilted_inner hQ h]
  linarith only [hl,hv]

/-- The squared displacement is O(u/n) under a single slope bound. -/
theorem column_near (hu : 2*k+2*u ≤ n) {A : ℝ}
    (ha : n * (Tilt.d (moment Q v) (2*k) - Tilt.d (moment Q v) n) ≤ A) :
    n * ‖((tiltOp Q v (2*k))^u) (column Q v k) - column Q v k‖^2 ≤
      2 * u * A * exp A := by
  let x := 2*(u:ℝ)*(Tilt.d (moment Q v) (2*k) - Tilt.d (moment Q v) n)
  have hd := sub_nonneg.mpr (h.slope (show 2*k ≤ n by omega))
  have xu : 2*(u:ℝ) ≤ n := by exact_mod_cast (show 2*u ≤ n by omega)
  have xp : 0 ≤ x := mul_nonneg (by positivity) hd
  have xA : x ≤ A := (mul_le_mul_of_nonneg_right xu hd).trans ha
  have hx : exp x - 1 ≤ x * exp A := by
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at t
    linarith only [t, mul_le_mul_of_nonneg_left (exp_le_exp.mpr xA) xp]
  have hn : n*x ≤ 2*u*A := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*(u:ℝ) by positivity)]
  apply (mul_le_mul_of_nonneg_left ((column_shift hQ h hu).trans hx) (Nat.cast_nonneg n)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (exp_pos A).le

theorem column_near_record (hu : 2*k+2*u ≤ n) (hk : 1 ≤ 2*k)
    {g : Seq} (hg : ∀ i, 1 ≤ i → 0 < g i) (hr : Tilt.Record (moment Q v) g n)
    {M L : ℝ} (hm : (n:ℝ) ≤ M*(2*(k:ℝ))) (hl : log (g (2*k) / g n) ≤ L) :
    n * ‖((tiltOp Q v (2*k))^u) (column Q v k) - column Q v k‖^2 ≤
      2 * u * (M*L) * exp (M*L) := by
  apply column_near hQ h hu
  exact Tilt.record_window h hg hr hk (by omega) (by simpa using hm) hl

omit h

/-- The ordinary coefficients in this renewal are the actual diagonal
of a transitive symmetric operator. The mass and the lower fixed-shift
condition concern the first-return coefficients after normalization. -/
theorem normalized_critical_limsup (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (ht : Transitive e Q o) (h0 : 0 < ‖Q‖)
    {p f : Seq} (heq : ∀ i, p i = entry e (Q^i) o o)
    (hr : Renewal p f) {l : ℝ} (hl : 0 < l)
    (hf : HasSum (reweight ‖Q‖⁻¹ f) (1-l))
    (hs : ∀ i j, 0 < p i → 0 < p j → ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ n in atTop, r * reweight ‖Q‖⁻¹ f n ≤ reweight ‖Q‖⁻¹ f (n-i-j)) :
    limsup (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n}) = l^2 := by
  let w := ‖Q‖⁻¹
  have hw : 0 < w := inv_pos.mpr h0
  have rad := (normalized_even he hb hQ ht h0).2.2
  have radius (z : ℝ) (hz : 1 < z) : ¬ Summable (reweight z (reweight w p)) := by
    intro hsum
    apply rad (z^2) (by nlinarith)
    have t := hsum.comp_injective (show Function.Injective (fun i : ℕ => 2*i) from
      fun i j hij => by dsimp at hij; omega)
    unfold reweight
    simpa only [Function.comp_def, reweight, heq, w, inv_pow, ← pow_mul, div_eq_mul_inv] using t
  have supp (n : ℕ) : 0 < reweight w p n ↔ 0 < p n := by
    exact mul_pos_iff_of_pos_right (pow_pos hw n)
  have t := (hr.reweighted hw.le).critical_limsup hl hf radius
    (fun i j hi hj => hs i j ((supp i).mp hi) ((supp j).mp hj))
  have ratio : (fun n => reweight w f n / reweight w p n) = fun n => f n / p n := by
    funext n
    exact mul_div_mul_right _ _ (pow_pos hw n).ne'
  have suppeq : {n | 0 < reweight w p n} = {n | 0 < p n} := Set.ext supp
  rw [ratio, suppeq] at t
  exact t

end HilbertKernel
end RandomWalks
