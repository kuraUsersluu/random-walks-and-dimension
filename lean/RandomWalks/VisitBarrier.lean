import RandomWalks.CompressionDrop
import RandomWalks.ReturnTail

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace Compression
open ReversibleChain FiniteDoob ReturnTail

variable {V : Type*} [Fintype V] (c : Compression V) {a : Seq} {s b B : ℝ}
variable {j n N t : ℕ}

/-- At elapsed time j from the first step, sum the chances of visiting z
in the original time window n through N. A fixed λ^N cancels all negative
powers in the comparison with the ambient kernel. -/
def visits (n N j : ℕ) (x z : V) : ℝ :=
  c.lam ^ N * ∑ i ∈ Ico n (N+1), steps c.K (i-j) x z

lemma visits_step (hj : j < n) (N : ℕ) (x z : V) :
    c.visits n N j x z = ∑ y, c.K x y * c.visits n N (j+1) y z := by
  unfold visits
  simp_rw [mul_left_comm (c.K x _) (c.lam ^ N), ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i hi
  have hn := (mem_Ico.mp hi).1
  rw [show i-j = i-(j+1)+1 by omega, steps]

lemma shift_bound (f : Seq) (hf : ∀ i, 0 ≤ f i)
    (hj : j ≤ n) (ht : t ≤ n-j) (N : ℕ) :
    ∑ i ∈ Ico n (N+1), f (i-j) ≤ late f t N := by
  have h : Set.InjOn (fun i : ℕ => i-j) (Ico n (N+1) : Finset ℕ) := by
    intro i hi k hk he
    have hi' := (mem_Ico.mp hi).1
    have hk' := (mem_Ico.mp hk).1
    change i-j = k-j at he
    omega
  rw [← sum_image h]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,hl'⟩ := mem_Ico.mp hl
  exact mem_Ico.mpr ⟨by omega, by omega⟩

lemma distance_discount {x z : V} (h : c.height z + b ≤ c.height x) :
    c.f z ≤ Real.exp (-b) * c.f x := by
  have ht := Real.exp_le_exp.mpr (show c.height z ≤ -b + c.height x by linarith)
  rwa [height, height, Real.exp_add, Real.exp_log (c.pos x), Real.exp_log (c.pos z)] at ht

variable (A : c.Ambient a s b B)
lemma attenuated (hj : j ≤ N) (x z : V) :
    c.lam^N * steps c.K j x z ≤ steps c.Q j x z * c.f z / c.f x := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c.lam_pos.le c.le_one hj)
    (steps_nonneg c.K_nonneg j x z)).trans_eq ?_
  rw [eq_div_iff (c.pos x).ne', mul_right_comm, c.similarity]

include A

lemma after_rise (ha : ∀ i, 0 ≤ a i) (hj : j ≤ n) (ht : t ≤ n-j)
    (N : ℕ) {x z : V} (hr : c.height z + b ≤ c.height x) :
    c.visits n N j x z ≤ Real.exp (-b) * late a t N := by
  unfold visits
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shift_bound a ha hj ht N)
    (Real.exp_pos (-b)).le)
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ico.mp hi).2
  refine (c.attenuated (show i-j ≤ N by omega) x z).trans ?_
  rw [div_le_iff₀ (c.pos x), mul_right_comm, mul_comm (Real.exp _ * c.f x)]
  exact mul_le_mul (A.entry _ x z) (c.distance_discount hr) (c.pos z).le (ha _)

lemma all_visits (ha : ∀ i, 0 ≤ a i) (N : ℕ) (x z : V) :
    c.lam^N * (∑ i ∈ range (N+1), steps c.K i x z) ≤ cumul a N := by
  induction N generalizing x with
  | zero =>
    simp only [cumul, pow_zero, one_mul, zero_add, sum_range_one]
    simpa only [steps] using A.entry 0 x z
  | succ N ih =>
    by_cases hx : x = z
    · subst x
      rw [cumul, mul_sum]
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      have he := c.attenuated hi' z z
      rw [mul_div_cancel_right₀ _ (c.pos z).ne'] at he
      exact he.trans (A.entry i z z)
    rw [sum_range_succ', steps, if_neg hx, add_zero]
    have ht (y : V) :
        c.lam^(N+1) * (∑ i ∈ range (N+1), steps c.K i y z) ≤ cumul a N := by
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one c.lam_pos.le c.le_one (Nat.le_succ N))
        (sum_nonneg fun i _ => steps_nonneg c.K_nonneg i y z)).trans (ih y)
    simp_rw [steps]
    rw [sum_comm, mul_sum]
    refine le_trans ?_ (cumul_mono ha (Nat.le_succ N))
    calc
      _ ≤ ∑ y, c.K x y * cumul a N := by
          apply sum_le_sum
          intro y _
          rw [← mul_sum, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ht y) (c.K_nonneg x y)
      _ = _ := by rw [← sum_mul, K_total, one_mul]

theorem before_rise (ha : ∀ i, 0 ≤ a i) (hj : j ≤ n) (N : ℕ) (x z : V) :
    c.visits n N j x z ≤ cumul a N := by
  have hs := shift_bound (fun i => steps c.K i x z) (fun i => steps_nonneg c.K_nonneg i x z)
    hj (Nat.zero_le _) N
  rw [late, Nat.Ico_zero_eq_range] at hs
  exact (mul_le_mul_of_nonneg_left hs (pow_nonneg c.lam_pos.le N)).trans
    (c.all_visits A ha N x z)

omit A

/-- Expected excess over C on the paths that have yet to rise by b.
C will bound the entire remaining visit count after a rise. -/
def excess (b : ℝ) (n N j : ℕ) (C : ℝ) : ℝ :=
  c.chain.expect (j+1) (fun x =>
    c.alive b x j * (c.visits n N j (x (j+1)) (x 1) - C))

lemma extend_alive (b : ℝ) (p : Path V (j+1)) (y : V) :
    c.alive b (state (extend p y)) j = c.alive b (state p) j :=
  c.alive_prefix b j _ _ (fun _ hi => state_extend p y hi)

/-- An elementary replacement for the stopped-chain argument. The
expected excess increases when paths that just crossed are discarded,
because their excess is nonpositive. -/
theorem excess_step (hj : j < n) {C : ℝ}
    (hc : ∀ x z, c.height z + b ≤ c.height x → c.visits n N (j+1) x z ≤ C) :
    c.excess b n N j C ≤ c.excess b n N (j+1) C := by
  rw [excess, excess, c.chain.expect_succ (j+1)]
  apply mean_le c.chain.weight_nonneg
  intro p
  let x := state p
  change c.alive b x j * (c.visits n N j (x (j+1)) (x 1) - C) ≤ _
  calc
    _ = ∑ y, c.K (x (j+1)) y *
          (c.alive b x j * (c.visits n N (j+1) y (x 1) - C)) := by
      simp_rw [mul_left_comm (c.K (x (j+1)) _) (c.alive b x j), ← mul_sum,
        mul_sub (c.K (x (j+1)) _), sum_sub_distrib, ← sum_mul, c.K_total,
        one_mul, c.visits_step hj]
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (c.K_nonneg _ _)
      rw [alive, c.extend_alive, state_last,
        state_extend p y (show 1 ≤ j+1 by omega)]
      split
      · rename_i hr
        rw [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (c.alive_bounds _ _ _).1
          (sub_nonpos.mpr (hc _ _ hr))
      · exact le_refl _

lemma excess_mono (hj : j < n) {C : ℝ}
    (hc : ∀ t ≤ j, ∀ x z, c.height z + b ≤ c.height x → c.visits n N t x z ≤ C) :
    c.excess b n N 0 C ≤ c.excess b n N j C := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    exact (ih (by omega) (fun t ht => hc t (by omega))).trans
      (c.excess_step (by omega) (hc (j+1) le_rfl))

include A

theorem excess_upper (ha : ∀ i, 0 ≤ a i) (hB : 0 ≤ B) (hb : 0 < b)
    (hj : j < n) (ht : t ≤ n-j) (N : ℕ) :
    c.excess b n N 0 (Real.exp (-b) * late a t N) ≤
      10 * √B / (b * √(j+1 : ℕ)) * cumul a N := by
  let C := Real.exp (-b) * late a t N
  have hC : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (late_nonneg ha _ _)
  have hc (l : ℕ) (hl : l ≤ j) (x z : V) (hr : c.height z + b ≤ c.height x) :
      c.visits n N l x z ≤ C :=
    c.after_rise A ha (by omega) (by omega) N hr
  refine (c.excess_mono hj hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (c.survival hB hb A.rows j)
    (sum_nonneg (s := range (N+1)) fun i _ => ha i))
  unfold excess ReversibleChain.expect mean
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (c.chain.weight_nonneg p)
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ hC).trans (c.before_rise A ha hj.le N _ _))
    (c.alive_bounds _ _ _).1

omit A

/-- Accumulated diagonal loss at the first-step endpoint. -/
def gap (a : Seq) (n N : ℕ) (x : V) : ℝ :=
  ∑ i ∈ Ico n (N+1), (a i - steps c.Q i x x)

include A

lemma gap_nonneg (n N : ℕ) (x : V) : 0 ≤ c.gap a n N x :=
  sum_nonneg fun i _ => sub_nonneg.mpr (A.entry i x x)

lemma gap_mean (n N : ℕ) :
    ∑ x, c.f x^2 * c.gap a n N x ≤ ((N : ℝ)+1) * (1-c.lam^N) := by
  simp only [gap, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ Ico n (N+1), (1-c.lam^N) := by
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_Ico.mp hi).2
      exact (A.loss i).trans (sub_le_sub le_rfl
        (pow_le_pow_of_le_one c.lam_pos.le c.le_one hi'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      apply mul_le_mul_of_nonneg_right _
        (sub_nonneg.mpr (pow_le_one₀ c.lam_pos.le c.le_one))
      exact_mod_cast Nat.sub_le (N+1) n

lemma initial_gap (n N : ℕ) (x : V) :
    c.lam^N * late a n N ≤ c.visits n N 0 x x + c.gap a n N x := by
  rw [late, visits, gap, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [Nat.sub_zero]
  have h : steps c.Q i x x ≤ steps c.K i x x := by
    rw [← c.diagonal]
    exact mul_le_of_le_one_left (steps_nonneg c.K_nonneg _ _ _)
      (pow_le_one₀ c.lam_pos.le c.le_one)
  have hd := mul_le_of_le_one_left (sub_nonneg.mpr (A.entry i x x))
    (pow_le_one₀ c.lam_pos.le c.le_one (n := N))
  linarith only [hd, mul_le_mul_of_nonneg_left h (pow_nonneg c.lam_pos.le N)]

theorem excess_lower (n N : ℕ) (C : ℝ) :
    c.mass b * (c.lam^N * late a n N - C) ≤
      c.excess b n N 0 C + ((N : ℝ)+1) * (1-c.lam^N) := by
  have hm : c.chain.expect 1 (fun x => c.first b (x 0) (x 1)) = c.mass b :=
    c.expect_edge (c.first b)
  have hg : c.chain.expect 1 (fun x => c.gap a n N (x 1)) ≤ ((N : ℝ)+1) * (1-c.lam^N) :=
    (c.chain.stationary (c.gap a n N) (le_refl 1)).trans_le (c.gap_mean A n N)
  refine le_trans ?_ (add_le_add le_rfl hg)
  rw [← hm, mul_comm]
  unfold excess ReversibleChain.expect
  rw [← mean_mul, ← mean_add]
  apply mean_le c.chain.weight_nonneg
  intro p
  let x := state p 0
  let y := state p 1
  change (c.lam^N * late a n N - C) * c.first b x y ≤
    c.first b x y * (c.visits n N 0 y y - C) + c.gap a n N y
  linarith only [mul_le_mul_of_nonneg_left (c.initial_gap A n N y) (c.first_nonneg b x y),
    mul_le_of_le_one_left (c.gap_nonneg A n N y) (c.first_le b x y)]

end Compression
end RandomWalks
