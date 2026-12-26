import RandomWalks.CountingL2

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
open L2

/-- A symmetric nonnegative array with uniformly bounded row sums. -/
structure Kernel (V : Type*) where
  q : V → V → ℝ
  B : ℝ
  nonneg : ∀ x y, 0 ≤ q x y
  symm : ∀ x y, q x y = q y x
  rows : ∀ x, Summable (q x)
  bound : ∀ x, ∑' y, q x y ≤ B
  B_nonneg : 0 ≤ B

namespace Kernel
variable {V : Type*} (K : Kernel V)

lemma point_le (x y : V) : K.q x y ≤ K.B :=
  ((K.rows x).le_tsum y (fun i _ => K.nonneg x i)).trans (K.bound x)

lemma val_le (f : L2 V) (x : V) : |val f x| ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, L2.norm_sq]
  exact (summable_sq f).le_tsum x (fun _ _ => sq_nonneg _)

lemma summable_row (f : L2 V) (x : V) : Summable (fun y => K.q x y * val f y) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((K.rows x).mul_right ‖f‖)
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg x y)]
  exact mul_le_mul_of_nonneg_left (val_le f y) (K.nonneg x y)

lemma summable_row_sq (f : L2 V) (x : V) : Summable (fun y => K.q x y * val f y ^ 2) :=
  Summable.of_nonneg_of_le (fun y => mul_nonneg (K.nonneg x y) (sq_nonneg _))
    (fun y => mul_le_mul_of_nonneg_right (K.point_le x y) (sq_nonneg _))
    ((summable_sq f).mul_left K.B)

def act (f : L2 V) (x : V) : ℝ := ∑' y, K.q x y * val f y

lemma schur_row (f : L2 V) (x : V) :
    K.act f x ^ 2 ≤ K.B * ∑' y, K.q x y * val f y ^ 2 := by
  let w := fun y => √(K.q x y)
  have hw (y : V) : w y ^ 2 = K.q x y := Real.sq_sqrt (K.nonneg x y)
  have hS : Summable (fun y => w y ^ 2) := by simp only [hw]; exact K.rows x
  have hT : Summable (fun y => (w y * val f y)^2) := by
    simp only [mul_pow, hw]
    exact K.summable_row_sq f x
  let u := ofFun w hS
  let v := ofFun (fun y => w y * val f y) hT
  have hu : ‖u‖^2 ≤ K.B := by
    simp only [L2.norm_sq, u, ofFun_val, hw]
    exact K.bound x
  have hv : ‖v‖^2 = ∑' y, K.q x y * val f y ^ 2 := by
    simp only [L2.norm_sq, v, ofFun_val, mul_pow, hw]
  have he : K.act f x = ⟪u,v⟫ := by
    simp only [inner_eq, u, v, ofFun_val, act, ← mul_assoc, ← sq, hw]
  rw [he, ← hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [← mul_pow, ← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_real_inner_le_norm _ _)

/-- Sum the rowwise Cauchy--Schwarz bounds using the column sums.
All exchanges of sums are between a finite and an absolutely summable
family. -/
lemma schur_partial (f : L2 V) (T : Finset V) :
    ∑ x ∈ T, K.act f x ^ 2 ≤ K.B ^ 2 * ‖f‖ ^ 2 := by
  let F : V → V → ℝ := fun x y => K.q x y * val f y ^ 2
  have hS (x : V) : Summable (F x) := K.summable_row_sq f x
  have hcol (y : V) : (∑ x ∈ T, F x y) ≤ K.B * val f y ^ 2 := by
    unfold F
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simp_rw [fun x => K.symm x y]
    exact ((K.rows y).sum_le_tsum T (fun x _ => K.nonneg y x)).trans (K.bound y)
  refine (sum_le_sum fun x _ => K.schur_row f x).trans ?_
  rw [← mul_sum, sq K.B, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ K.B_nonneg
  have ht : Summable (fun y => ∑ x ∈ T, F x y) := summable_sum fun x _ => hS x
  have he := ht.tsum_le_tsum hcol ((summable_sq f).mul_left K.B)
  rw [Summable.tsum_finsetSum (fun x _ => hS x), tsum_mul_left, ← L2.norm_sq] at he
  exact he

lemma summable_act (f : L2 V) : Summable (fun x => K.act f x ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (K.schur_partial f)

def linear : L2 V →ₗ[ℝ] L2 V where
  toFun f := ofFun (K.act f) (K.summable_act f)
  map_add' f g := by
    apply L2.ext
    intro x
    simp only [ofFun_val, add_apply, act, mul_add]
    exact (K.summable_row f x).tsum_add (K.summable_row g x)
  map_smul' a f := by
    apply L2.ext
    intro x
    simp only [ofFun_val, smul_apply, act, RingHom.id_apply,
      mul_left_comm (K.q x _) a, tsum_mul_left]

lemma schur (f : L2 V) : ‖K.linear f‖ ≤ K.B * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.B_nonneg (norm_nonneg _))).mp
  rw [L2.norm_sq, mul_pow]
  exact (K.summable_act f).tsum_le_of_sum_le (K.schur_partial f)

def op : L2 V →L[ℝ] L2 V := K.linear.mkContinuous K.B K.schur

lemma op_apply (f : L2 V) (x : V) :
    val (K.op f) x = ∑' y, K.q x y * val f y := rfl

lemma norm_le : ‖K.op‖ ≤ K.B := K.op.opNorm_le_bound K.B_nonneg K.schur

lemma entry_eq (x y : V) : HilbertKernel.entry delta K.op x y = K.q x y := by
  classical
  rw [HilbertKernel.entry, inner_delta, op_apply]
  simp only [delta, ofFun_val, mul_ite, mul_zero, mul_one, tsum_ite_eq]

lemma symmetric : K.op.IsSymmetric := by
  intro f g
  change ⟪K.op f,g⟫ = ⟪f,K.op g⟫
  have ht := (innerSL ℝ f).hasSum (K.op.hasSum (expansion g))
  have h (i : V) : ⟪f,K.op (delta i)⟫ = val (K.op f) i := by
    rw [real_inner_comm, inner_eq, op_apply]
    apply tsum_congr
    intro j
    rw [← inner_delta (K.op (delta i)) j]
    change HilbertKernel.entry delta K.op j i * val f j = _
    rw [entry_eq, K.symm j i]
  have he : HasSum (fun i => val (K.op f) i * val g i) ⟪f,K.op g⟫ := by
    simpa only [map_smul, innerSL_apply_apply, inner_delta, real_inner_smul_right, smul_eq_mul,
      h, mul_comm] using ht
  exact he.tsum_eq

open scoped Classical in
/-- Powers calculated as series of real transition weights. -/
def power : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | i+1, x, y => ∑' z, K.q x z * power i z y

theorem power_eq (i : ℕ) (x y : V) :
    K.power i x y = HilbertKernel.entry delta (K.op^i) x y := by
  induction i generalizing x with
  | zero =>
    classical
    rw [power, HilbertKernel.entry, pow_zero, ContinuousLinearMap.one_apply,
      orthonormal_iff_ite.mp (orthonormal V)]
  | succ i ih =>
    rw [power, pow_succ', ← (HilbertKernel.compose expansion K.op (K.op^i) x y).tsum_eq]
    simp only [entry_eq, ih]

theorem power_series (i : ℕ) (x y : V) :
    HasSum (fun z => K.q x z * K.power i z y) (K.power (i+1) x y) := by
  simp only [power_eq, pow_succ']
  simpa only [entry_eq] using HilbertKernel.compose expansion K.op (K.op^i) x y

/-- It suffices to test positive semidefiniteness on finite submatrices. -/
theorem positive (h : ∀ (T : Finset V) (f : V → ℝ),
    0 ≤ ∑ x ∈ T, f x * ∑ y ∈ T, K.q x y * f y) (v : L2 V) :
    0 ≤ ⟪v,K.op v⟫ := by
  let g : V → ℝ := fun x => ⟪delta x,v⟫
  let u : Finset V → L2 V := fun T => ∑ i ∈ T, g i • delta i
  have hu : Tendsto u atTop (𝓝 v) := expansion v
  refine ge_of_tendsto (hu.inner (𝕜 := ℝ) ((K.op.continuous.tendsto v).comp hu))
    (Eventually.of_forall ?_)
  intro T
  change 0 ≤ ⟪u T,K.op (u T)⟫
  unfold u
  rw [HilbertKernel.finite_form]
  simp only [entry_eq]
  exact h T g

/-- Power decay for an array on any vertex set. The norm is the induced
norm on real square-summable functions with counting measure. -/
theorem decay {s b : ℝ}
    (hp : ∀ (T : Finset V) (f : V → ℝ),
      0 ≤ ∑ x ∈ T, f x * ∑ y ∈ T, K.q x y * f y)
    (h1 : ‖K.op‖ = 1) (o : V)
    (hd : ∀ i x, K.power i x x = K.power i o o)
    (hs : 0 < s) (hb : 0 < b)
    (hl : ∀ x, Real.exp (2*b) ≤ ∑' y, if s ≤ K.q x y then K.q x y else 0) :
    Summable (fun i => K.power i o o) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
        (∑' i : ℕ, K.power (n+i) o o) ≤ D / √n ∧
          K.power n o o ≤ 4 * D / ((n : ℝ) * √n) := by
  simp only [power_eq] at hd ⊢
  refine HilbertKernel.decay (orthonormal V) expansion K.symmetric (K.positive hp) h1
    (fun x y => by rw [K.entry_eq]; exact K.nonneg x y) o hd
    (B := K.B) ?_ ?_ hs hb ?_
  · intro x
    exact (show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)).symm ▸
      K.rows x
  · simpa only [K.entry_eq] using K.bound
  · simpa only [K.entry_eq] using hl

/-- Every symmetric vertex-transitive stochastic array of norm below
one has the same power bound, including at odd lengths. -/
theorem return_bound (hr : ∀ x, ∑' y, K.q x y = 1) (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)
    (hrho : ‖K.op‖ < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      K.power n o o ≤ D * ‖K.op‖^n / ((n : ℝ) * √n) := by
  simp only [power_eq]
  refine HilbertKernel.return_bound (orthonormal V) expansion K.symmetric
    (fun x y => by rw [K.entry_eq]; exact K.nonneg x y) ?_ o ?_ hrho
  · intro x
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  · simpa only [HilbertKernel.Transitive, K.entry_eq] using htr

end Kernel
end Counting
end RandomWalks
