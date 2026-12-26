import RandomWalks.TiltKernel

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Killed

/-! Renewal by killing at a single coordinate. The one-sided operator
R P records paths avoiding the root after departure. The symmetric
operator R P R gives the moment representation for first returns. -/

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E} {o : V} {v : E}
open HilbertKernel

def erase (v : E) : E →L[ℝ] E :=
  1 - (innerSL ℝ v).smulRight v

def kill (P : E →L[ℝ] E) (v : E) : E →L[ℝ] E :=
  erase v * P * erase v

def avoid (P : E →L[ℝ] E) (v : E) (n : ℕ) : E :=
  ((erase v * P)^n) v

def first (P : E →L[ℝ] E) (v : E) : Seq
  | 0 => 0
  | n+1 => ⟪v,P (avoid P v n)⟫

lemma erase_apply (v f : E) : erase v f = f - ⟪v,f⟫ • v := rfl

lemma erase_symm (v : E) : (erase v).IsSymmetric := by
  intro x y
  change ⟪erase v x,y⟫ = ⟪x,erase v y⟫
  rw [erase_apply, erase_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x v, mul_comm]

lemma kill_symm (hP : P.IsSymmetric) (v : E) : (kill P v).IsSymmetric := by
  intro x y
  change ⟪kill P v x,y⟫ = ⟪x,kill P v y⟫
  simp only [kill, ContinuousLinearMap.mul_apply, (erase_symm v).apply_clm, hP.apply_clm]

lemma erase_idem (hv : ‖v‖ = 1) (x : E) : erase v (erase v x) = erase v x := by
  simp [erase_apply, inner_sub_right, real_inner_smul_right, hv]

lemma erase_norm (hv : ‖v‖ = 1) (x : E) : ‖erase v x‖ ≤ ‖x‖ := by
  have h : ‖erase v x‖^2 = ‖x‖^2 - ⟪v,x⟫^2 := by
    rw [← real_inner_self_eq_norm_sq, (erase_symm v).apply_clm, erase_idem hv,
      erase_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x v, sq ⟪x,v⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.le.trans (sub_le_self _ (sq_nonneg _)))

lemma kill_norm (hv : ‖v‖ = 1) (x : E) : ‖kill P v x‖ ≤ ‖P‖ * ‖x‖ := by
  rw [kill, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  exact (erase_norm hv _).trans ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (erase_norm hv x) (norm_nonneg _)))

lemma avoid_zero (P : E →L[ℝ] E) (v : E) : avoid P v 0 = v := by simp [avoid]

lemma avoid_succ (P : E →L[ℝ] E) (v : E) (n : ℕ) :
    avoid P v (n+1) = erase v (P (avoid P v n)) := by
  rw [avoid, pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, avoid]

lemma avoid_fixed (hv : ‖v‖ = 1) (n : ℕ) : erase v (avoid P v (n+1)) = avoid P v (n+1) := by
  rw [avoid_succ, erase_idem hv]

lemma avoid_kill (hv : ‖v‖ = 1) (n : ℕ) :
    avoid P v (n+1) = ((kill P v)^n) (avoid P v 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ← ih, kill,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, avoid_fixed hv,
      avoid_succ P v (n+1)]

theorem first_moment (hP : P.IsSymmetric) (hv : ‖v‖ = 1) (n : ℕ) :
    first P v (n+2) = moment (kill P v) (avoid P v 1) n := by
  rw [first, ← hP.apply_clm, moment, ← avoid_kill hv n, avoid_succ P v 0,
    avoid_zero, (erase_symm v).apply_clm, avoid_fixed hv]

/-- Split the column according to the time of its last visit to v. -/
theorem last_visit (P : E →L[ℝ] E) (hv : ‖v‖ = 1) (n : ℕ) :
    (P^n) v = ∑ i ∈ range (n+1), moment P v i • avoid P v (n-i) := by
  induction n with
  | zero => simp [avoid_zero, moment_zero, hv]
  | succ n ih =>
    have eq : (P^(n+1)) v = (erase v * P) ((P^n) v) + moment P v (n+1) • v := by
      rw [moment, pow_succ', ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply, erase_apply, sub_add_cancel]
    rw [eq, ih, map_sum, sum_range_succ _ (n+1), Nat.sub_self, avoid_zero]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [map_smul, ContinuousLinearMap.mul_apply, show n+1-i = n-i+1 by omega, avoid_succ]

theorem renewal_eq (P : E →L[ℝ] E) (hv : ‖v‖ = 1) :
    moment P v = unitMass + conv (first P v) (moment P v) := by
  rw [conv_comm]
  funext n
  cases n with
  | zero => simp [moment_zero, hv, unitMass, conv, first]
  | succ n =>
    change ⟪v,(P^(n+1)) v⟫ = unitMass (n+1) + conv (moment P v) (first P v) (n+1)
    rw [pow_succ', ContinuousLinearMap.mul_apply, last_visit P hv n, map_sum,
      inner_sum, conv, sum_range_succ _ (n+1), Nat.sub_self, first, mul_zero, add_zero,
      unitMass, if_neg (by omega : n+1 ≠ 0), zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [map_smul, real_inner_smul_right, show n+1-i = n-i+1 by omega, first]

open scoped Classical in
lemma erase_entry (he : Orthonormal ℝ e) (P : E →L[ℝ] E) (x y : V) :
    HilbertKernel.entry e (erase (e o)*P) x y = if x = o then 0 else HilbertKernel.entry e P x y := by
  classical
  rw [HilbertKernel.entry, ContinuousLinearMap.mul_apply, erase_apply, inner_sub_right,
    real_inner_smul_right, orthonormal_iff_ite.mp he, HilbertKernel.entry]
  split <;> simp_all

theorem renewal (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hn : ∀ x y, 0 ≤ HilbertKernel.entry e P x y) (o : V) :
    Renewal (moment P (e o)) (first P (e o)) := by
  refine ⟨fun n => nonneg_pow he hb hn n o o, ?_, rfl, renewal_eq P (he.norm_eq_one o)⟩
  rintro (_|n)
  · exact le_rfl
  have h : ∀ x y, 0 ≤ HilbertKernel.entry e (erase (e o)*P) x y := by
    intro x y
    rw [erase_entry he]
    split
    · exact le_rfl
    · exact hn _ _
  exact HasSum.nonneg (fun z => mul_nonneg (hn o z) (nonneg_pow he hb h n z o))
    (compose hb P ((erase (e o)*P)^n) o o)

open scoped Classical in
/-- One-step summation of paths ending away from the deleted root. -/
theorem avoid_series (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (P : E →L[ℝ] E) (o x : V) (n : ℕ) :
    HasSum (fun y => (if x = o then 0 else HilbertKernel.entry e P x y) *
      ⟪e y,avoid P (e o) n⟫) ⟪e x,avoid P (e o) (n+1)⟫ := by
  have h := compose hb (erase (e o)*P) ((erase (e o)*P)^n) x o
  simp_rw [erase_entry he] at h
  unfold avoid
  rw [pow_succ']
  exact h

theorem first_series (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (P : E →L[ℝ] E) (o : V) (n : ℕ) :
    HasSum (fun y => HilbertKernel.entry e P o y * ⟪e y,avoid P (e o) n⟫)
      (first P (e o) (n+1)) :=
  compose hb P ((erase (e o)*P)^n) o o

theorem first_scale (P : E →L[ℝ] E) (v : E) (z : ℝ) :
    first (z • P) v = reweight z (first P v) := by
  funext n
  cases n with
  | zero => simp [first, reweight]
  | succ n =>
    rw [first, reweight, first, avoid, avoid, mul_smul_comm, smul_pow,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul,
      real_inner_smul_right, real_inner_smul_right, pow_succ]
    ring

end Killed
end RandomWalks
