import RandomWalks.RecordMaximum

open Filter Finset Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Compression
open ReversibleChain FiniteDoob

variable {V : Type*} [Fintype V] (c : Compression V)
    {s j : ℕ} {b C U M B : ℝ} {W : ℕ → V → V → ℝ} {r : V → ℝ}

lemma weighted_step
    (hw : ∀ x z, W j x z ≤ (∑ y, c.K x y * W (j+1) y z) + U*r x)
    (hc : ∀ x z, c.height z + b ≤ c.height x → W (j+1) x z ≤ C) :
    c.stopped b C W j ≤ c.stopped b C W (j+1) + U*c.weighted b r j := by
  rw [weighted,ReversibleChain.expect,←mean_mul,stopped,stopped,c.chain.expect_succ (j+1),
    ReversibleChain.expect,←mean_add]
  apply mean_le c.chain.weight_nonneg
  intro p
  let x := state p
  change c.alive b x j * (W j (x (j+1)) (x 1) - C) ≤ _
  calc
    _ ≤ (∑ y, c.K (x (j+1)) y *
          (c.alive b x j * (W (j+1) y (x 1) - C))) + U*(c.alive b x j * r (x (j+1))) := by
      simp_rw [mul_left_comm (c.K (x (j+1)) _) (c.alive b x j),←mul_sum,
        mul_sub (c.K (x (j+1)) _),sum_sub_distrib,←sum_mul,c.K_total,one_mul]
      have a := c.alive_bounds b x j
      linarith only [mul_le_mul_of_nonneg_left (hw (x (j+1)) (x 1)) a.1]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      refine sum_le_sum fun y _ => ?_
      apply mul_le_mul_of_nonneg_left _ (c.K_nonneg _ _)
      rw [alive,c.extend_alive,state_last,state_extend p y (by omega : 1 ≤ j+1)]
      split
      · rename_i h'
        rw [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (c.alive_bounds _ _ _).1
          (sub_nonpos.mpr (hc _ _ h'))
      · exact le_rfl

lemma weighted_steps
    (hw : ∀ i < s, ∀ x z, W i x z ≤ (∑ y, c.K x y * W (i+1) y z) + U*r x)
    (hc : ∀ i ≤ s, ∀ x z, c.height z + b ≤ c.height x → W i x z ≤ C) :
    c.stopped b C W 0 ≤ c.stopped b C W s + U * ∑ j ∈ range s, c.weighted b r j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    linarith only [ih (fun i hi => hw i (by omega)) (fun i hi => hc i (by omega)),
      c.weighted_step (hw s (Nat.lt_succ_self _)) (hc (s+1) le_rfl)]

theorem weighted_stop
    (hb : 0 < b) (hB : 0 ≤ B) (hq : ∀ x, ∑ y, c.Q x y ≤ B)
    (hr : ∀ x, 0 ≤ r x)
    (hm : ((s+1:ℕ):ℝ)^2 * (∑ x, c.f x^2 * (r x)^2) ≤ M^2)
    (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hw : ∀ i < s, ∀ x z, W i x z ≤ (∑ y, c.K x y * W (i+1) y z) + U*r x)
    (hc : ∀ i ≤ s, ∀ x z, c.height z + b ≤ c.height x → W i x z ≤ C)
    (hf : ∀ x z, W s x z ≤ U) :
    c.stopped b C W 0 ≤ U * ((10*√B + 96*B + M^2) / (b * √(s+1:ℕ))) := by
  have t : c.stopped b C W s ≤ U*(10 * √B / (b * √(s+1:ℕ))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (c.survival hB hb hq s) hU)
    rw [stopped,ReversibleChain.expect,ReversibleChain.expect,←mean_mul]
    apply mean_le c.chain.weight_nonneg
    intro p
    rw [mul_comm U]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hC).trans (hf _ _))
      (c.alive_bounds b _ _).1
  apply (c.weighted_steps hw hc).trans
  apply (add_le_add t (mul_le_mul_of_nonneg_left (c.weighted_bound hb hB hq hr hm) hU)).trans_eq
  ring

/-- The initial return count can have a smaller terminal vector than
the stationary one. Its mean shortfall only has to be a small constant. -/
theorem weighted_initial {T δ : ℝ} (hT : 0 ≤ T) (e : V → ℝ)
    (he : ∀ x, 0 ≤ e x) (hd : ∑ x, c.f x^2 * e x ≤ δ)
    (hw : ∀ x, T - T*e x ≤ W 0 x x) :
    (c.mass b - δ)*T - c.mass b*C ≤ c.stopped b C W 0 := by
  have t := (c.chain.stationary (n := 1) e (le_refl 1)).le.trans hd
  have u := c.stopped_initial (b := b) (C := C) (W := fun _ _ _ => T) (fun _ => rfl)
  have z : c.stopped b C (fun _ _ _ => T) 0 ≤ c.stopped b C W 0 +
      T*c.chain.expect 1 (fun x => e (x 1)) := by
    rw [stopped,stopped,ReversibleChain.expect,ReversibleChain.expect,
      ReversibleChain.expect,←mean_mul,←mean_add]
    apply mean_le c.chain.weight_nonneg
    intro p
    let x := state p
    let y := x 1
    change c.alive b x 0 * (T-C) ≤ c.alive b x 0 * (W 0 y y-C) + T*e y
    have a := c.alive_bounds b x 0
    linarith only [mul_le_mul_of_nonneg_left (hw y) a.1,
      mul_le_of_le_one_left (mul_nonneg hT (he y)) a.2]
  rw [u] at z
  linarith only [z,mul_le_mul_of_nonneg_left t hT]

end Compression
end RandomWalks
