import RandomWalks.VisitBarrier

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks
namespace Compression
open ReturnTail

def rate (s b B : ℝ) : ℝ := 20 * √B / (s^2 * b * √(1 - Real.exp (-b)))

variable {s b B : ℝ} {a : Seq} {n N j : ℕ}

lemma beta_lt (hb : 0 < b) : Real.exp (-b) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

lemma rate_nonneg (hs : 0 < s) (hb : 0 < b) (B : ℝ) : 0 ≤ rate s b B := by
  have ht := sub_pos.mpr (beta_lt hb)
  unfold rate
  positivity

lemma survival_rate (hs : 0 < s) (hb : 0 < b) (B : ℝ) (hn : 1 ≤ n)
    (hj : (1 - Real.exp (-b)) * n ≤ ((j+1 : ℕ) : ℝ)) :
    10 * √B / (b * √(j+1 : ℕ)) / (s^2/2) ≤ rate s b B / √n := by
  have ht := sub_pos.mpr (beta_lt hb)
  have he := Real.sqrt_le_sqrt hj
  rw [Real.sqrt_mul ht.le] at he
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity)
      (show 0 < b * (√(1 - Real.exp (-b)) * √n) by positivity)
      (mul_le_mul_of_nonneg_left he hb.le)) (by positivity : (0 : ℝ) ≤ s^2/2)) ?_
  unfold rate
  exact le_of_eq (by ring)

theorem finite_bound {V : Type*} [Fintype V] (c : Compression V)
    (A : c.Ambient a s b B) (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hb : 0 < b) (hB : 0 ≤ B)
    (hnear : 1 - c.lam^2 ≤ s^2/2) (hn : 1 ≤ n) (N : ℕ) :
    c.lam^N * late a n N - Real.exp (-b) * late a ⌈Real.exp (-b) * n⌉₊ N ≤
      rate s b B / √n * cumul a N + ((N : ℝ)+1) * (1-c.lam^N) / (s^2/2) := by
  let t := ⌈Real.exp (-b) * n⌉₊
  let j := n - t
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have htn : t ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) (beta_lt hb).le)
  have hj : j < n := by unfold j; omega
  have he : t ≤ n-j := by unfold j; omega
  have htime : (1 - Real.exp (-b)) * n ≤ ((j+1 : ℕ) : ℝ) := by
    have hle := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp (-b) * n)
    unfold j t
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub htn]
    linarith only [hle]
  have hu : 0 ≤ cumul a N := sum_nonneg fun i _ => ha i
  have hm := c.mass_lower A hs hnear
  have hm' : 0 < c.mass b := lt_of_lt_of_le (by positivity) hm
  let C := Real.exp (-b) * late a t N
  have h := (c.excess_lower A n N C).trans
    (add_le_add (c.excess_upper A ha hB hb hj he N) le_rfl)
  rw [mul_comm (c.mass b)] at h
  have h' := (le_div_iff₀ hm').mpr h
  have h0 := sub_nonneg.mpr (pow_le_one₀ c.lam_pos.le c.le_one (n := N))
  refine h'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hm).trans ?_)
  rw [add_div, mul_div_right_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (survival_rate hs hb B hn htime) hu) le_rfl

section Limit
variable {V : ℕ → Type*} [∀ l, Fintype (V l)] (c : ∀ l, Compression (V l))
    (A : ∀ l, (c l).Ambient a s b B)
    (hl : Tendsto (fun l => (c l).lam) atTop (𝓝 1))
include A hl

/-- Take λ to one with the integer endpoints fixed. The finite vertex
sets may vary and the stationary probabilities of the first drop need
not have a limit. -/
theorem recurrence (ha : ∀ i, 0 ≤ a i)
    (hs : 0 < s) (hb : 0 < b) (hB : 0 ≤ B) (N : ℕ) :
    Recurrence a N (Real.exp (-b)) (rate s b B) := by
  intro n hn _
  let C := Real.exp (-b) * late a ⌈Real.exp (-b) * n⌉₊ N
  let U := rate s b B / √n * cumul a N
  have hp (m : ℕ) : Tendsto (fun l => (c l).lam ^ m) atTop (𝓝 1) := by
    simpa only [one_pow] using hl.pow m
  have he : ∀ᶠ l in atTop, 1 - (c l).lam^2 ≤ s^2/2 := by
    have hlt : 1 - s^2/2 < 1 := sub_lt_self _ (by positivity)
    filter_upwards [(hp 2).eventually_const_le hlt] with l h
    linarith only [h]
  have hleft : Tendsto (fun l => (c l).lam^N * late a n N - C) atTop
      (𝓝 (late a n N - C)) := by
    simpa only [one_mul] using ((hp N).mul_const (late a n N)).sub_const C
  have hright : Tendsto (fun l => U + ((N : ℝ)+1) * (1-(c l).lam^N)/(s^2/2))
      atTop (𝓝 U) := by
    have ht := (((hp N).const_sub 1).const_mul ((N : ℝ)+1)).div_const (s^2/2)
    simpa only [sub_self, mul_zero, zero_div, add_zero] using ht.const_add U
  apply sub_le_iff_le_add.mp
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [he] with l h
  exact (c l).finite_bound (A l) ha hs hb hB h hn N

/-- The power estimate from a sequence of finite compressions. -/
theorem decay (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hmono : Antitone a)
    (hs : 0 < s) (hb : 0 < b) (hB : 0 ≤ B) :
    Summable a ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      (∑' i : ℕ, a (n+i)) ≤ D / √n ∧ a n ≤ 4 * D / ((n : ℝ) * √n) :=
  ReturnTail.decay ha ha' hmono (Real.exp_pos _) (beta_lt hb) (rate_nonneg hs hb B)
    (recurrence c A hl ha hs hb hB)

end Limit

end Compression
end RandomWalks
