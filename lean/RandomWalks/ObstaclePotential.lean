import RandomWalks.Obstacle

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {v w r : ℝ}

lemma even_sum (n : ℕ) : (n:ℝ) * evenPart A.p n ≤ A.S (2*n) := by
  have hs (k : ℕ) : (k:ℝ) * evenPart A.p n ≤ A.S (2*k) ∨ n < k := by
    induction k with
    | zero => left; simp [S]
    | succ k ih =>
      rcases lt_or_ge n (k+1) with h|h
      · exact Or.inr h
      left
      have ht := ih.resolve_right (by omega)
      rw [S] at ht
      rw [Nat.cast_succ,add_mul,one_mul,S,Nat.mul_succ,sum_range_succ,sum_range_succ]
      apply le_trans (add_le_add ht (A.even_antitone (show k ≤ n by omega)))
      exact le_add_of_nonneg_right (A.ret _)
  exact (hs n).resolve_right (lt_irrefl n)

theorem upper (hv : 0 < v) (n : ℕ) :
    (n:ℝ) * evenPart A.p n ≤ A.U v + 2*n/v := by
  simpa using (A.even_sum n).trans (A.S_upper hv (2*n))

lemma norm_bound (hv : 0 < v) : A.U v ≤ ‖A.f‖^2 * A.T v := by
  rcases (A.U_nonneg hv).eq_or_lt with h|h
  · rw [←h]
    have := A.cost v hv
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [←sq]
  calc
    _ ≤ (‖A.f‖ * ‖A.u v‖)^2 := pow_le_pow_left₀ h.le (real_inner_le_norm _ _) _
    _ = ‖A.f‖^2 * ‖A.u v‖^2 := mul_pow _ _ _
    _ ≤ ‖A.f‖^2 * (A.U v * A.T v) := mul_le_mul_of_nonneg_left
      (A.max_test v hv) (by positivity)
    _ = _ := by ring

/-- A geometric bound for the root potential, including exponents
arbitrarily close to the critical case. -/
theorem potential (hr : 0 < r)
    (ht : ∀ᶠ v : ℝ in atTop, A.T v/v ≤ v^r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in atTop, A.U v ≤ C * v^r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and ht)
  have hn := (hN N le_rfl).1
  have hp : 0 < 1 - 1/(2:ℝ)^r := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (one_lt_rpow (by norm_num) hr))
  let C := max (‖A.f‖^2 * (2*N)) (3/(1 - 1/(2:ℝ)^r))
  have hc : 3/(1 - 1/(2:ℝ)^r) ≤ C := le_max_right _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,?_⟩
  let rec ind (k : ℕ) (x : ℝ) (hx : N ≤ x) (hk : x ≤ (2:ℝ)^k * N) :
      A.U x ≤ C * x^r := by
    have h := (hN x hx).1
    have hu := (hN x hx).2
    by_cases hz : x ≤ 2*N
    · apply (A.norm_bound h).trans
      calc
        _ ≤ ‖A.f‖^2 * (x^r*x) := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ h).mp hu) (by positivity)
        _ = (‖A.f‖^2*x) * x^r := by ring
        _ ≤ C * x^r := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans (le_max_left _ _))
          (by positivity)
    · cases k with
      | zero => rw [pow_zero,one_mul] at hk; linarith
      | succ k =>
        have hb : x/2 ≤ (2:ℝ)^k * N := by rw [pow_succ] at hk; linarith
        have hi := ind k (x/2) (by linarith) hb
        rw [div_rpow h.le (by norm_num : (0:ℝ) ≤ 2)] at hi
        have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hc)
          (show 0 ≤ x^r by positivity)
        rw [mul_sub, mul_one,sub_mul] at hv
        rw [div_eq_mul_one_div (x^r)] at hi
        linarith only [A.U_step h,hi,hv,hu]
  filter_upwards [eventually_ge_atTop N] with x hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (x/N) (by norm_num : (1:ℝ)<2)
  exact ind k x hx ((div_lt_iff₀ hn).mp hk).le

end RandomWalks.Dimension.Obstacle
