import RandomWalks.BlockAssignment

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

lemma prefix_sum {z : ℝ} (hz : 0 ≤ z) (J : ℕ) :
    (∑ j ∈ range J, if (2:ℝ)^j ≤ z then (2:ℝ)^j else 0) ≤ 2*z := by
  have h (M : ℕ) : (∑ j ∈ range M, if (2:ℝ)^j ≤ z then (2:ℝ)^j else 0) ≤ (2:ℝ)^M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ,pow_succ]
      split
      · linarith
      · linarith [show (0:ℝ) ≤ 2^M by positivity]
  induction J with
  | zero => simp [hz]
  | succ J ih =>
    rw [sum_range_succ]
    split
    · linarith [h J]
    · simpa using ih

lemma suffix_sum {T : ℝ} (ht : 0 < T) (J : ℕ) :
    (∑ j ∈ range J, if T ≤ (2:ℝ)^j then 1/(2:ℝ)^j else 0) ≤ 2/T := by
  suffices he : (∑ j ∈ range J, if T ≤ (2:ℝ)^j then 1/(2:ℝ)^j else 0) ≤
      max 0 (2/T-2/(2:ℝ)^J) by
    exact he.trans (max_le (by positivity) (sub_le_self _ (by positivity)))
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,pow_succ]
    have hp : (0:ℝ) < 2^J := by positivity
    have he : 2/((2:ℝ)^J*2) = 1/2^J := by field_simp
    rw [he]
    have id : (2:ℝ)/2^J = 2*(1/2^J) := by ring
    split
    next h =>
      have hm := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ht h
      rw [max_eq_right (sub_nonneg.mpr hm),id] at ih
      exact le_trans (by linarith : _ ≤ 2/T-1/(2:ℝ)^J) (le_max_right _ _)
    next h =>
      rw [add_zero]
      rw [id] at ih
      exact ih.trans (max_le_max le_rfl (by linarith [show (0:ℝ) < 1/2^J by positivity]))

variable {δ T : ℝ}

lemma part_sum (hd : 0 < δ) (T : ℝ) {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (∑ j ∈ range J, μ.part δ T m ((2:ℝ)^j)) ≤ 2 * (if T ≤ (m:ℝ)^2 then μ.Q δ m else 0) := by
  by_cases h : T ≤ (m:ℝ)^2
  · have e : ∀ j : ℕ, μ.part δ T m ((2:ℝ)^j) =
        (if (2:ℝ)^j ≤ δ*m^2 then (2:ℝ)^j else 0)/(δ*m^2)*μ.Q δ m := by
      intro j
      unfold part
      simp only [h,true_and]
      split <;> simp
    simp only [e,div_eq_mul_inv,←sum_mul,if_pos h]
    rw [←div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (μ.Q_nonneg δ m)
    exact (div_le_iff₀ (by positivity)).mpr (prefix_sum (by positivity) J)
  · simp [part,h]

/-- Summation over block lengths with an arbitrary lower cutoff. -/
theorem grouping (hd : 0 < δ) (hd1 : δ ≤ 1) (ht : 0 < T) (J : ℕ) :
    (∑ j ∈ range J, if T ≤ (2:ℝ)^j then μ.term δ (2^j) else 0) ≤
    130/(δ*T) + 4 * exp 48 *
      ∑ i ∈ range J, if T ≤ ((2:ℝ)^i)^2 then μ.Q δ (2^i) else 0 := by
  calc
    _ ≤ ∑ j ∈ range J, (65/δ*(if T ≤ (2:ℝ)^j then 1/(2:ℝ)^j else 0) +
        2 * exp 48 * ∑ i ∈ range J, μ.part δ T (2^i) ((2:ℝ)^j)) := by
      refine sum_le_sum fun j hj => ?_
      split
      next h =>
        rw [show 65/δ*(1/(2:ℝ)^j) = 65/(δ*2^j) by field_simp]
        exact μ.assign hd hd1 (mem_range.mp hj) h
      next =>
        rw [mul_zero,zero_add]
        exact mul_nonneg (by positivity) (sum_nonneg fun i _ => μ.part_nonneg hd _ _ (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_comm (s := range J) (t := range J)]
      apply add_le_add
      · apply le_trans (mul_le_mul_of_nonneg_left (suffix_sum ht J) (by positivity : 0 ≤ 65/δ))
        exact le_of_eq (by field_simp; ring)
      · rw [show 4 * exp 48 = 2 * exp 48 * 2 by ring,mul_assoc (2 * exp 48) 2, mul_sum _ _ (2:ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine sum_le_sum fun i _ => ?_
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using
          μ.part_sum hd T (show 0 < (2:ℕ)^i by positivity) J

end RandomWalks.Law
