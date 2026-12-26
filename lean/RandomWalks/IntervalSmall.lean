import RandomWalks.IntervalVisits

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace Interval
open ReturnTail

lemma choose_constants {B M b s ε δ₀ : ℝ} (hM : 0 < M)
    (hb : 0 < b) (hs : 0 < s) (he : 0 < ε) (hd : 0 < δ₀) :
    ∃ (A : ℝ) (k : ℕ) (δ : ℝ), 0 < A ∧ 0 < δ ∧ δ ≤ δ₀ ∧ 4*δ ≤ s^2 ∧
      3*k*δ*M + A*(10*√(B+1)/(b*√(k+1:ℕ))) + M^2/A ≤ ε := by
  let A := 3*M^2/ε
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((30*A*√(B+1)/(ε*b))^2)
  have u : 30*A*√(B+1)/(ε*b) ≤ √(k+1:ℕ) := by
    apply Real.le_sqrt_of_sq_le
    rw [Nat.cast_succ]
    linarith only [hk]
  have v : A*(10*√(B+1)/(b*√(k+1:ℕ))) ≤ ε/3 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity : 0 < ε*b)).mp u]
  let δ := min (min δ₀ (s^2/4)) (ε/(9*(k+1:ℕ)*M))
  have hp : 0 < δ := by unfold δ; positivity
  have t := (le_div_iff₀ (by positivity : 0 < 9*(k+1:ℕ)*M)).mp
    (show δ ≤ ε/(9*(k+1:ℕ)*M) from min_le_right _ _)
  rw [Nat.cast_succ] at t
  have q := (min_le_left (min δ₀ (s^2/4)) (ε/(9*(k+1:ℕ)*M)))
  have y : M^2/A = ε/3 := by unfold A; field_simp
  exact ⟨A,k,δ,hA,hp,q.trans (min_le_left _ _),
    by linarith only [show δ ≤ s^2/4 from q.trans (min_le_right _ _)],
    by linarith only [v,t,y,mul_pos hp hM]⟩

lemma shift_small {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∃ L : ℕ, k < L ∧ ∀ (a : Seq) (N : ℕ), (∀ i, 0 ≤ a i) → L ≤ N →
      (∀ i j, i ≤ j → j ≤ N → a j ≤ a i) →
      late a (L-k) N ≤ late a L N + η*cumul a N := by
  obtain ⟨m,hm⟩ := exists_nat_gt (k/η)
  have hm' : 0 < (m:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  refine ⟨m+k,by omega,?_⟩
  intro a N ha hn hu
  rw [Nat.add_sub_cancel,late,←sum_Ico_consecutive a (Nat.le_add_right m k)
    (by omega : m+k ≤ N+1),add_comm]
  apply add_le_add le_rfl
  have p : (m:ℝ)*a m ≤ cumul a N := by
    have t := sum_le_sum (s := range m)
      (fun i hi => hu i m (mem_range.mp hi).le (by omega))
    rw [sum_const,card_range,nsmul_eq_mul] at t
    exact t.trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : m ≤ N+1)) (fun i _ _ => ha i))
  have t := sum_le_sum (s := Ico m (m+k))
    (fun i hi => hu m i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega))
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul] at t
  apply t.trans
  linarith only [mul_le_mul_of_nonneg_left p hη.le,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hm).le (ha m)]

/-- A single choice of the compression accuracy and cutoff works
for all spaces and windows satisfying the bounds. -/
theorem small_relative {U : Type*} {B M b s η δ₀ : ℝ} (hB : 0 ≤ B) (hM : 0 < M)
    (hb : 0 < b) (hs : 0 < s) (he : 0 < η) (hd₀ : 0 < δ₀) :
    ∃ (L : ℕ) (δ : ℝ), 0 < L ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ {a : Seq} {N : ℕ} {D : L2 U →L[ℝ] L2 U}, L ≤ N →
      (∀ i, 0 ≤ a i) → (∀ i j, i ≤ j → j ≤ N → a j ≤ a i) →
      D.IsSymmetric → (∀ x y, 0 ≤ H D 1 x y) →
      (∀ i x y, H D i x y ≤ a i) → (∀ i x, H D i x x = a i) → ‖D‖ ≤ 2 →
      (∀ x (T : Finset U), ∑ y ∈ T, H D 1 x y ≤ B) →
      (∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H D 1 x y / (1+δ)) ∧
        exp (2*b) ≤ ∑ y ∈ T, H D 1 x y / (1+δ)) →
      Window D N δ M → late a L N ≤ η*cumul a N := by
  have hp : 0 < 1-exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  let t := (1-exp (-b))*η/2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨A,k,δ,hA,hδ,hδ₀,hsmall,hc⟩ :=
    choose_constants (B := B) hM hb hs (show 0 < s^2/2*t by positivity) hd₀
  obtain ⟨L,hL,hshift⟩ := shift_small ht k
  refine ⟨L,δ,by omega,hδ,hδ₀,?_⟩
  intro a N D hn ha hu hD hd hbound hdiag hN hr hh w
  have hf := (w.late_estimate hD hd hδ ha hbound hL hb hs hB hA hdiag hN hsmall hr hh).trans
    (mul_le_mul_of_nonneg_left hc (cumul_nonneg ha N))
  rw [mul_left_comm (cumul a N)] at hf
  have hx := (mul_le_mul_iff_right₀ (show 0 < s^2/2 by positivity)).mp hf
  have hy := mul_le_mul_of_nonneg_left (hshift a N ha hn hu) (exp_pos (-b)).le
  have hz := mul_le_of_le_one_left (mul_nonneg ht.le (cumul_nonneg ha N))
    (by linarith : exp (-b) ≤ 1)
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold t at hx hy hz
  linarith only [hx,hy,hz]

end Interval
end Counting
end RandomWalks
