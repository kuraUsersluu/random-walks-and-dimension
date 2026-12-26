import RandomWalks.TiltWalk

open Filter Finset Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Compression
open ReversibleChain FiniteDoob

/-! An approximate comparison of visit counts on a finite auxiliary
chain. Only a fixed number of steps is used on this chain. -/

variable {V : Type*} [Fintype V] (c : Compression V)
    {s j : ℕ} {b C E U M B A : ℝ} {W : ℕ → V → V → ℝ}

def stopped (b C : ℝ) (W : ℕ → V → V → ℝ) (j : ℕ) : ℝ :=
  c.chain.expect (j+1) fun x => c.alive b x j * (W j (x (j+1)) (x 1) - C)

lemma stopped_initial {T : ℝ} (h : ∀ x, W 0 x x = T) :
    c.stopped b C W 0 = c.mass b * (T-C) := by
  rw [stopped]
  simp only [alive,h]
  rw [c.expect_edge (fun x y => c.first b x y * (T-C))]
  simp only [mass,←mul_assoc,←sum_mul]

lemma stopped_step (hr : V → ℝ) (hr0 : ∀ x, 0 ≤ hr x)
    (hre : ∑ x, c.f x ^ 2 * hr x ≤ E)
    (hw : ∀ x z, W j x z ≤ (∑ y, c.K x y * W (j+1) y z) + hr x)
    (hc : ∀ x z, c.height z + b ≤ c.height x → W (j+1) x z ≤ C) :
    c.stopped b C W j ≤ c.stopped b C W (j+1) + E := by
  have h := c.chain.stationary (n := j+1) hr (le_refl _)
  have t : c.chain.expect (j+1) (fun x => hr (x (j+1))) ≤ E := h.le.trans hre
  apply le_trans _ (add_le_add le_rfl t)
  rw [stopped,stopped,c.chain.expect_succ (j+1),ReversibleChain.expect,
    ReversibleChain.expect,←mean_add]
  apply mean_le c.chain.weight_nonneg
  intro p
  let x := state p
  change c.alive b x j * (W j (x (j+1)) (x 1) - C) ≤ _
  calc
    _ ≤ (∑ y, c.K (x (j+1)) y *
          (c.alive b x j * (W (j+1) y (x 1) - C))) + hr (x (j+1)) := by
      simp_rw [mul_left_comm (c.K (x (j+1)) _) (c.alive b x j),←mul_sum,
        mul_sub (c.K (x (j+1)) _),sum_sub_distrib,←sum_mul,c.K_total,one_mul]
      have a := c.alive_bounds b x j
      linarith only [mul_le_mul_of_nonneg_left (hw (x (j+1)) (x 1)) a.1,
        mul_le_of_le_one_left (hr0 (x (j+1))) a.2]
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

theorem stopped_sum
    (hw : ∀ i < s, ∃ r : V → ℝ, (∀ x, 0 ≤ r x) ∧ (∑ x, c.f x ^ 2 * r x ≤ E) ∧
      ∀ x z, W i x z ≤ (∑ y, c.K x y * W (i+1) y z) + r x)
    (hc : ∀ i ≤ s, ∀ x z, c.height z + b ≤ c.height x → W i x z ≤ C) :
    c.stopped b C W 0 ≤ c.stopped b C W s + s*E := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨r,hr,he,hu⟩ := hw s (by omega)
    rw [Nat.cast_succ]
    linarith only [ih (fun i hi => hw i (by omega)) (fun i hi => hc i (by omega)),
      c.stopped_step r hr he hu (hc (s+1) le_rfl)]

theorem stopped_final (hB : 0 ≤ B) (hb : 0 < b) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hr : ∀ x, ∑ y, c.Q x y ≤ B) (hA : 0 < A)
    (v : V → ℝ) (hv : ∑ x, c.f x^2 * (v x)^2 ≤ M^2)
    (ht : ∀ x z, W s x z ≤ U*v x) :
    c.stopped b C W s ≤ U*(A*(10*√B/(b*√(s+1:ℕ))) + M^2/A) := by
  have u : c.stopped b C W s ≤
      U*(A * c.chain.expect (s+1) (fun x => c.alive b x s) +
        c.chain.expect (s+1) (fun x => (v (x (s+1)))^2) / A) := by
    rw [stopped]
    unfold ReversibleChain.expect mean
    rw [mul_sum,sum_div,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun p _ => ?_
    let x := state p
    let l := c.alive b x s
    let z := v (x (s+1))
    have h := c.alive_bounds b x s
    have hl : l*z ≤ A*l + z^2/A := by
      have u : l^2 ≤ l := by nlinarith only [show 0 ≤ l from h.1, show l ≤ 1 from h.2]
      have e : A*(z^2/A) = z^2 := by field_simp
      apply (mul_le_mul_iff_right₀ hA).mp
      linarith only [sq_nonneg (A*l-z),mul_le_mul_of_nonneg_left u (sq_nonneg A),
        sq_nonneg z, e, mul_nonneg (sq_nonneg A) (show 0 ≤ l from h.1)]
    have hw : l*(W s (x (s+1)) (x 1)-C) ≤ U*(A*l+z^2/A) := by
      have ht' : W s (x (s+1)) (x 1) ≤ U*z := ht _ _
      linarith only [mul_le_mul_of_nonneg_left (sub_le_self _ hC |>.trans ht')
        (show 0 ≤ l from h.1),mul_le_mul_of_nonneg_left hl hU]
    apply (mul_le_mul_of_nonneg_left hw (c.chain.weight_nonneg p)).trans_eq
    dsimp [l,z,x]
    ring
  refine u.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (c.survival hB hb hr s) hA.le) ?_) hU)
  rw [c.chain.stationary (fun x => (v x)^2) (le_refl (s+1))]
  exact div_le_div_of_nonneg_right hv hA.le

end Compression
end RandomWalks
