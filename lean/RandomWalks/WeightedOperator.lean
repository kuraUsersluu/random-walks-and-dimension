import RandomWalks.WeightedOptimal

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
open Counting Counting.L2

variable {V : Type*} (G : Weighted V)

def read (g : L2 V) (x : V) := val g x / √(G.m x)

def lift (f : V → ℝ) (hf : Summable (fun x => G.m x*f x^2)) : L2 V :=
  ofFun (fun x => √(G.m x)*f x) (by
    simp only [mul_pow,fun x => sq_sqrt (G.mpos x).le]
    exact hf)

lemma read_lift (f : V → ℝ) (hf : Summable (fun x => G.m x*f x^2)) :
    G.read (G.lift f hf) = f := by
  ext x
  rw [read,lift,ofFun_val,mul_div_cancel_left₀ _ (sqrt_pos.mpr (G.mpos x)).ne']

lemma val_read (g : L2 V) (x : V) : val g x = √(G.m x)*G.read g x := by
  rw [read,mul_div_cancel₀ _ (sqrt_pos.mpr (G.mpos x)).ne']

lemma inner_weight (f g : L2 V) (x : V) :
    val f x * val g x = G.m x * G.read f x * G.read g x := by
  rw [G.val_read f x,G.val_read g x,mul_mul_mul_comm,←sq,sq_sqrt (G.mpos x).le,mul_assoc]

lemma norm_weight (f : L2 V) (x : V) :
    val f x ^ 2 = G.m x * G.read f x ^ 2 := by
  rw [G.val_read f x,mul_pow,sq_sqrt (G.mpos x).le]

lemma P_sq (f : V → ℝ) (x : V) : G.P f x ^ 2 ≤ G.P (fun y => f y ^ 2) x := by
  have h := G.P_nonneg (f := fun y => f y ^ 2 - (2*G.P f x)*f y + G.P f x ^ 2)
    (fun y => by linarith only [sq_nonneg (f y-G.P f x)]) x
  rw [G.P_add,G.P_sub,G.P_smul,G.P_constant] at h
  linarith only [h]

lemma sum_transfer {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hs : Summable (fun y => G.m y*f y)) (S : Finset V) :
    ∑ x ∈ S, G.m x*G.P f x ≤ ∑' y, G.m y*f y := by
  classical
  let T := S.biUnion G.nbr
  have he (x : V) (hx : x ∈ S) : G.P f x = ∑ y ∈ T, G.p x y*f y :=
    G.restrict_sum T f x (fun y hy h => (h (mem_biUnion.mpr ⟨x,hx,hy⟩)).elim)
  apply le_trans _ (hs.sum_le_tsum T (fun y _ => mul_nonneg (G.mpos y).le (hf y)))
  rw [sum_congr (s₁ := S) (s₂ := S) rfl
    (fun x hx => congrArg (G.m x * ·) (he x hx))]
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  exact sum_le_sum fun y _ => by
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (G.reverse_bound y) (hf y)

lemma partial_norm (g : L2 V) (S : Finset V) :
    ∑ x ∈ S, G.m x * G.P (G.read g) x ^ 2 ≤ ‖g‖^2 := by
  have hs := summable_sq g
  simp_rw [G.norm_weight] at hs
  have ht := G.sum_transfer (fun y => sq_nonneg (G.read g y)) hs S
  rw [L2.norm_sq]
  simp_rw [G.norm_weight]
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (G.P_sq (G.read g) x) (G.mpos x).le).trans ht

lemma summable_P (g : L2 V) : Summable (fun x => G.m x * G.P (G.read g) x ^ 2) :=
  summable_of_sum_le (fun x => mul_nonneg (G.mpos x).le (sq_nonneg _)) (G.partial_norm g)

def linear : L2 V →ₗ[ℝ] L2 V where
  toFun g := G.lift _ (G.summable_P g)
  map_add' f g := by
    apply L2.ext
    intro x
    simp only [lift,ofFun_val,P,read,add_apply,add_div,mul_add,sum_add_distrib]
  map_smul' a f := by
    apply L2.ext
    intro x
    simp only [lift,ofFun_val,P,read,smul_apply,RingHom.id_apply,mul_div_assoc,
      mul_left_comm (G.p x _) a,←mul_sum]
    ring

lemma norm_linear (g : L2 V) : ‖G.linear g‖ ≤ ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [L2.norm_sq]
  change (∑' x, (√(G.m x)*G.P (G.read g) x)^2) ≤ _
  simp only [mul_pow,fun x => sq_sqrt (G.mpos x).le]
  exact (G.summable_P g).tsum_le_of_sum_le (G.partial_norm g)

def op : L2 V →L[ℝ] L2 V := G.linear.mkContinuous 1
  (fun g => by simpa only [one_mul] using G.norm_linear g)

lemma norm_op : ‖G.op‖ ≤ 1 := G.op.opNorm_le_bound zero_le_one
  (fun g => by rw [one_mul]; exact G.norm_linear g)

lemma read_op (g : L2 V) : G.read (G.op g) = G.P (G.read g) :=
  G.read_lift _ (G.summable_P g)

lemma op_val (g : L2 V) (x : V) :
    val (G.op g) x = √(G.m x)*G.P (G.read g) x := rfl

end RandomWalks.Weighted
