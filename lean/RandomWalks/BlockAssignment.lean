import RandomWalks.BlockScale

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

/-- The summand attached to a return cost. -/
def term (δ : ℝ) (n : ℕ) := exp (-(256*(μ.cost n^2/((n:ℝ)*δ))))

/-- Fraction of the bound at block length m allocated to time n. -/
def part (δ T : ℝ) (m : ℕ) (n : ℝ) :=
  if T ≤ (m:ℝ)^2 ∧ n ≤ δ*m^2 then n/(δ*m^2)*μ.Q δ m else 0

variable {δ T : ℝ}

lemma part_nonneg (hd : 0 < δ) (T : ℝ) (m : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ μ.part δ T m n := by
  unfold part
  split
  · exact mul_nonneg (by positivity) (μ.Q_nonneg δ m)
  · exact le_rfl

lemma match_scale (hd : 0 < δ) (hd1 : δ ≤ 1) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (ht : T ≤ (↑(k*m : ℕ):ℝ))
    (hh : 16+64*(μ.cost (k*m)^2 / ((↑(k*m : ℕ):ℝ)*δ)) ≤ δ*m^2/(↑(k*m : ℕ):ℝ))
    (hu : δ*m^2/(↑(k*m : ℕ):ℝ) ≤ 64+256*(μ.cost (k*m)^2/((↑(k*m : ℕ):ℝ)*δ))) :
    μ.term δ (k*m) ≤ 2 * exp 48 * μ.part δ T m (↑(k*m : ℕ):ℝ) := by
  have hp : (0:ℝ) < (↑(k*m : ℕ):ℝ) := by positivity
  have hx : 0 ≤ μ.cost (k*m)^2 / ((↑(k*m : ℕ):ℝ)*δ) := by positivity
  have hs : (↑(k*m : ℕ):ℝ) ≤ δ*m^2 :=
    (one_le_div hp).mp (by linarith)
  have hm' : T ≤ (m:ℝ)^2 :=
    (ht.trans hs).trans (mul_le_of_le_one_left (by positivity) hd1)
  have h := charge hx hu (μ.divisions hd hm hk hh)
  unfold term part
  rw [if_pos ⟨hm',hs⟩]
  have hδ : 0 < δ*(m:ℝ)^2 := by positivity
  field_simp at h ⊢
  linarith

lemma assign (hd : 0 < δ) (hd1 : δ ≤ 1) {j J : ℕ} (hj : j < J)
    (ht : T ≤ (2:ℝ)^j) :
    μ.term δ (2^j) ≤ 65/(δ*(2:ℝ)^j) +
      2 * exp 48 * ∑ i ∈ range J, μ.part δ T (2^i) ((2:ℝ)^j) := by
  let x := μ.cost (2^j)^2/((2:ℝ)^j*δ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hn : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  obtain ⟨i,hh,hu⟩ := choose_scale hd hd1 hn hx
  have hnn (l : ℕ) (_ : l ∈ range J) : 0 ≤ μ.part δ T (2^l) ((2:ℝ)^j) :=
    μ.part_nonneg hd _ _ (by positivity)
  by_cases hi : i ≤ j
  · let k := (2:ℕ)^(j-i)
    have hk : 1 ≤ k := show 0 < (2:ℕ)^(j-i) by positivity
    have hm : 1 ≤ (2:ℕ)^i := show 0 < (2:ℕ)^i by positivity
    have he : k*2^i = (2:ℕ)^j := by
      unfold k
      rw [←pow_add,Nat.sub_add_cancel hi]
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single_le_sum hnn (mem_range.mpr (lt_of_le_of_lt hi hj))) (by positivity))
    have hm' := μ.match_scale (T := T) hd hd1 hk hm
    rw [he] at hm'
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hm'
    exact hm' ht hh hu.le
  · have hj' : (2:ℝ)^j ≤ (2:ℝ)^i :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hsmall : (2:ℝ)^j*δ ≤ 64+256*x := by
      apply le_trans _ hu.le
      rw [le_div_iff₀ (by positivity)]
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj' 2) hd.le
      linarith
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (sum_nonneg hnn))
    unfold term
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact short_time hd (by positivity) hx hsmall

end RandomWalks.Law
