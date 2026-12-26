import RandomWalks.Compression

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks
namespace Compression
open Real ReversibleChain FiniteDoob

variable {V : Type*} [Fintype V] (c : Compression V)

/-- Tangency of exp at log 2 gives 2t ≤ exp t. -/
lemma exp_two (t : ℝ) : 2 * t ≤ exp t := by
  have h := add_one_le_exp (t - log 2)
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)] at h
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma sq_le_exp_pair (x : ℝ) : x^2 ≤ exp x + exp (-x) := by
  have h (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ exp y := by
    have ht : y ≤ exp (y/2) := by linarith only [exp_two (y/2)]
    have hs := mul_self_le_mul_self hy ht
    rw [← exp_add, add_halves] at hs
    simpa only [sq] using hs
  rcases le_total 0 x with hx | hx
  · exact (h x hx).trans (le_add_of_nonneg_right (exp_pos _).le)
  · have hn := h (-x) (neg_nonneg.mpr hx)
    rw [neg_sq] at hn
    exact hn.trans (le_add_of_nonneg_left (exp_pos _).le)

def height (x : V) : ℝ := log (c.f x)

lemma log_edge_sq (x y : V) :
    c.f x ^ 2 * c.K x y * (c.height y - c.height x)^2 ≤
      (c.Q x y * c.f y^2 + c.Q x y * c.f x^2) / c.lam := by
  have ht := sq_le_exp_pair (c.height y - c.height x)
  rw [height, height, neg_sub, exp_sub, exp_sub, exp_log (c.pos x), exp_log (c.pos y)] at ht
  refine (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (sq_nonneg _) (c.K_nonneg x y))).trans_eq ?_
  rw [edge_weight]
  have hl := c.lam_pos
  have hx := c.pos x
  have hy := c.pos y
  field_simp

theorem log_variance {B : ℝ} (hB : 0 ≤ B) (hr : ∀ x, ∑ y, c.Q x y ≤ B) :
    c.chain.variance c.height ≤ 4 * B := by
  have hrow : (∑ x, ∑ y, c.Q x y * c.f x^2) ≤ B := by
    simp_rw [← sum_mul]
    calc
      _ ≤ ∑ x, B * c.f x ^ 2 := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)
      _ = B := by rw [← mul_sum, c.norm, mul_one]
  have hcol : (∑ x, ∑ y, c.Q x y * c.f y^2) ≤ B := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun y _ =>
      sum_congr rfl fun x _ => by rw [c.symm x y])) hrow
  change (∑ x, c.f x ^ 2 * ∑ y, c.K x y * (c.height y - c.height x)^2) ≤ _
  simp only [mul_sum, ← mul_assoc]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => c.log_edge_sq x y).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [← div_eq_mul_inv, div_le_iff₀ c.lam_pos]
  simp_rw [← sum_mul] at hrow
  nlinarith only [hcol, hrow, mul_le_mul_of_nonneg_left c.half hB]

def first (b : ℝ) (x y : V) : ℝ :=
  if c.height y ≤ c.height x - 2*b then 1 else 0

def mass (b : ℝ) : ℝ :=
  ∑ x, c.f x ^ 2 * ∑ y, c.K x y * c.first b x y

lemma first_nonneg (b : ℝ) (x y : V) : 0 ≤ c.first b x y := by
  rw [first]
  split <;> norm_num

lemma first_le (b : ℝ) (x y : V) : c.first b x y ≤ 1 := by
  rw [first]
  split <;> norm_num

lemma mass_nonneg (b : ℝ) : 0 ≤ c.mass b :=
  sum_nonneg fun x _ => mul_nonneg (sq_nonneg (c.f x)) (sum_nonneg fun y _ =>
    mul_nonneg (c.K_nonneg x y) (c.first_nonneg b x y))

lemma heavy_drop {b s : ℝ} (hs : 0 < s) (x : V)
    (hh : exp (2*b) ≤ ∑ y with s ≤ c.Q x y, c.Q x y) :
    ∃ y, s ≤ c.Q x y ∧ c.height y ≤ c.height x - 2*b := by
  let S := univ.filter (fun y => s ≤ c.Q x y)
  have hne : S.Nonempty := by
    by_contra! he
    have hz : (∑ y ∈ S, c.Q x y) = 0 := by rw [he, sum_empty]
    exact (exp_pos _).not_ge (hh.trans_eq hz)
  by_contra! h'
  have hlt (y : V) (hy : y ∈ S) :
      c.Q x y * (c.f x / exp (2*b)) < c.Q x y * c.f y := by
    have hq := (mem_filter.mp hy).2
    apply mul_lt_mul_of_pos_left _ (hs.trans_le hq)
    have ht := exp_lt_exp.mpr (h' y hq)
    rw [height, height, exp_sub, exp_log (c.pos x), exp_log (c.pos y)] at ht
    exact ht
  have hsum := sum_lt_sum_of_nonempty hne hlt
  rw [← sum_mul] at hsum
  have hu : (∑ y ∈ S, c.Q x y * c.f y) ≤ c.f x := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun y _ _ => mul_nonneg (c.nonneg x y) (c.pos y).le)) ?_
    rw [c.eigen]
    exact mul_le_of_le_one_left (c.pos x).le c.le_one
  have ht := mul_le_mul_of_nonneg_right hh (div_pos (c.pos x) (exp_pos (2*b))).le
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at ht
  exact (hsum.trans_le hu).not_ge ht

lemma K_large {s : ℝ} (hs : 0 < s) {x y : V} (hxy : s ≤ c.Q x y) :
    s ^ 2 ≤ c.K x y := by
  have ht : c.Q x y * c.f x ≤ c.lam * c.f y := by
    rw [← c.eigen y, c.symm x y]
    exact single_le_sum (fun z _ => mul_nonneg (c.nonneg y z) (c.pos z).le) (mem_univ x)
  have h : s * c.f x ≤ c.f y :=
    ((mul_le_mul_of_nonneg_right hxy (c.pos x).le).trans ht).trans
      (mul_le_of_le_one_left (c.pos y).le c.le_one)
  rw [K, le_div_iff₀ (mul_pos c.lam_pos (c.pos x))]
  calc
    _ ≤ s^2 * c.f x := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (c.pos x).le c.le_one) (sq_nonneg _)
    _ = s * (s * c.f x) := by ring
    _ ≤ _ := mul_le_mul hxy h (mul_pos hs (c.pos x)).le (c.nonneg _ _)

theorem mass_lower {a : Seq} {s b B : ℝ} (A : c.Ambient a s b B)
    (hs : 0 < s) (hnear : 1 - c.lam^2 ≤ s^2/2) : s^2/2 ≤ c.mass b := by
  have h (x : V) : s^2 ≤
      (∑ y, c.K x y * c.first b x y) + (a 2 - steps c.Q 2 x x) := by
    by_cases hx : a 2 - steps c.Q 2 x x < s^2
    · obtain ⟨y,hy,he⟩ := c.heavy_drop hs x (A.heavy x hx)
      refine le_add_of_le_of_nonneg ?_ (sub_nonneg.mpr (A.entry 2 x x))
      have ht : s^2 ≤ c.K x y * c.first b x y := by
        rw [first, if_pos he, mul_one]
        exact c.K_large hs hy
      exact ht.trans (single_le_sum (fun z _ =>
        mul_nonneg (c.K_nonneg x z) (c.first_nonneg b x z)) (mem_univ y))
    · exact le_add_of_nonneg_of_le
        (sum_nonneg fun y _ => mul_nonneg (c.K_nonneg x y) (c.first_nonneg b x y))
        (not_lt.mp hx)
  have he := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (sq_nonneg (c.f x))
  simp only [mul_add, sum_add_distrib, ← sum_mul, c.norm, one_mul] at he
  unfold mass
  linarith only [he, A.loss 2, hnear]

lemma expect_edge (g : V → V → ℝ) :
    c.chain.expect 1 (fun x => g (x 0) (x 1)) =
      ∑ u, c.f u^2 * ∑ v, c.K u v * g u v := by
  have h1 : Through 0 (fun _ : ℕ → V => 1) := fun _ _ _ => rfl
  have he := c.chain.last_transition h1 g
  simp only [one_mul] at he
  exact he.trans (c.chain.initial (fun u => ∑ v, c.K u v * g u v))

/-- The first downward step has occurred and no rise by b from the
new starting value has occurred in the following j steps. -/
def alive (b : ℝ) (x : ℕ → V) : ℕ → ℝ
  | 0 => c.first b (x 0) (x 1)
  | j+1 => if c.height (x 1) + b ≤ c.height (x (j+2)) then 0 else alive b x j

lemma alive_bounds (b : ℝ) (x : ℕ → V) (j : ℕ) :
    0 ≤ c.alive b x j ∧ c.alive b x j ≤ 1 := by
  induction j with
  | zero => exact ⟨c.first_nonneg _ _ _, c.first_le _ _ _⟩
  | succ j ih =>
    rw [alive]
    split
    · norm_num
    · exact ih

lemma alive_prefix (b : ℝ) (j : ℕ) :
    Through (j+1) (fun x => c.alive b x j) := by
  induction j with
  | zero =>
    intro x y he
    simp only [alive, he 0 (by omega), he 1 (by omega)]
  | succ j ih =>
    intro x y he
    have hp : c.alive b x j = c.alive b y j := ih x y (fun i hi => he i (by omega))
    simp only [alive, he 1 (by omega), he (j+2) (by omega), hp]

lemma alive_below {b : ℝ} (hb : 0 < b) (x : ℕ → V) (j : ℕ)
    (h : c.alive b x j ≠ 0) :
    c.height (x 1) ≤ c.height (x 0) - 2*b ∧
    Maxima.Below (fun i => c.height (x i)) (j+1) b := by
  induction j with
  | zero =>
    rw [alive, first] at h
    split at h
    · rename_i ht
      refine ⟨ht, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      change c.height (x 1) ≤ c.height (x 0) - b
      linarith
    · contradiction
  | succ j ih =>
    rw [alive] at h
    split at h
    · contradiction
    · rename_i hr
      obtain ⟨he,hp⟩ := ih h
      refine ⟨he, ?_⟩
      intro i hi
      by_cases ht : i < j+1
      · exact hp i ht
      obtain rfl : i = j+1 := by omega
      change c.height (x (j+2)) ≤ c.height (x 0) - b
      linarith

/-- Unconditional version, retaining the mass of the initial step.
Dividing by the lower bound s²/2 gives the conditional constant 20. -/
theorem survival {B b : ℝ} (hB : 0 ≤ B) (hb : 0 < b) (hr : ∀ x, ∑ y, c.Q x y ≤ B)
    (j : ℕ) :
    c.chain.expect (j+1) (fun x => c.alive b x j) ≤ 10 * √B / (b * √(j+1 : ℕ)) := by
  classical
  have hm : c.chain.expect (j+1) (fun x => c.alive b x j) ≤
      c.chain.below c.height (j+1) b := by
    unfold ReversibleChain.expect mean below Maxima.belowMass
    apply sum_le_sum
    intro p _
    split
    · exact mul_le_of_le_one_right (c.chain.weight_nonneg p) (c.alive_bounds b (state p) j).2
    · rename_i h
      have hz : c.alive b (state p) j = 0 :=
        Classical.byContradiction fun hn => h (c.alive_below hb _ _ hn).2
      simp only [hz, mul_zero, le_refl]
  refine (hm.trans (c.chain.maximum c.height hb (Nat.succ_pos j))).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx := Real.sqrt_le_sqrt (c.log_variance hB hr)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) B,
    show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hx
  linarith

end Compression
end RandomWalks
