import RandomWalks.ObstacleEnds

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {v w K : ℝ}

/-- Upper bound using two independently chosen caps. Only the
increment of the potential appears in the first term. -/
theorem window (hv : 0 < v) (hw : 0 < w) (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)*evenPart A.p n ≤ 6*(A.U v-A.U w+2*n/v)+9*A.U w*A.T w/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : A.S (2*n) ≤ A.U v+2*n/v := by simpa using A.S_upper hv (2*n)
  have hs := A.deficit hw n
  have hc := A.late_block n hn
  have hm := sq_nonneg ((n:ℝ)*‖(A.P^n) A.f‖ - 3*‖A.u w‖)
  have ht : 6*(‖(A.P^n) A.f‖*‖A.u w‖) ≤
      (n:ℝ)*evenPart A.p n + 9*A.U w*A.T w/n := by
    rw [A.even_norm]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add (n:ℝ),mul_div_cancel₀ _ hp.ne']
    have hy : ‖A.u w‖^2 ≤ A.U w*A.T w := A.max_test w hw
    linarith only [hm,hy]
  linarith only [hc,hx,hs,ht]

lemma U_mono (hw : 0 < w) (he : w ≤ v) : A.U w ≤ A.U v := by
  rcases he.eq_or_lt with rfl | h
  · exact le_rfl
  have hv := hw.trans h
  have a := A.compare hv hw
  have b := A.compare hw hv
  field_simp at a b
  have ht : A.T w ≤ A.T v := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [a,b]
  apply le_of_mul_le_mul_left _ (mul_pos hv hw)
  linarith only [a,mul_le_mul_of_nonneg_right ht hw.le,
    mul_nonneg (A.cost w hw) (sub_nonneg.mpr h.le)]

lemma U_log (hw : 0 < w) (he : w ≤ v)
    (ht : ∀ x, w ≤ x → A.T x ≤ K*x) (hk : 0 < K) :
    A.U v ≤ A.U w + 3*K*(1+(log v-log w)/log 2) := by
  have hv := hw.trans_le he
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hg (k : ℕ) : w ≤ (2:ℝ)^k*w := le_mul_of_one_le_left hw.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hi (k : ℕ) : A.U ((2:ℝ)^k*w) ≤ A.U w + 3*K*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := hw.trans_le (hg (k+1))
      have hs := A.U_step hp
      have hu := (div_le_iff₀ hp).mpr (ht _ (hg (k+1)))
      have he' : (2:ℝ)^(k+1)*w/2 = (2:ℝ)^k*w := by rw [pow_succ]; ring
      rw [he'] at hs
      rw [Nat.cast_succ]
      linarith only [hs,hu,ih]
  have hex : ∃ k : ℕ, v ≤ (2:ℝ)^k*w := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (v/w) (by norm_num : (1:ℝ)<2)
    exact ⟨k,((div_lt_iff₀ hw).mp hk).le⟩
  let k := Nat.find hex
  have ht' : (k:ℝ) ≤ 1+(log v-log w)/log 2 := by
    by_cases h : k = 0
    · rw [h,Nat.cast_zero]
      exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr (log_le_log hw he)) h2.le)
    have hb : (2:ℝ)^(k-1)*w < v :=
      lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
    have hl := log_le_log (by positivity) hb.le
    rw [log_mul (by positivity) hw.ne',log_pow,Nat.cast_sub (by omega),Nat.cast_one] at hl
    rw [←sub_le_iff_le_add',le_div_iff₀ h2]
    linarith only [hl]
  exact ((A.U_mono hv (Nat.find_spec hex)).trans (hi k)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (by positivity)))

end RandomWalks.Dimension.Obstacle
