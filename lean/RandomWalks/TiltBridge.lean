import RandomWalks.TiltLimit

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt

theorem double_sum (u : Seq) (j : ℕ) :
    (∑ i ∈ range (2*j), u (i/2)) = 2*∑ i ∈ range j, u i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      show (2*j+1)/2 = j by omega, show 2*j/2 = j by omega]
    ring

theorem half_control {p w : Seq} (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    {m n : ℕ} (ht : ∀ i, m < i → 2*i ≤ n → p i * p (n-i) ≤ w (i/2)*p n) :
    conv (beyond m p) (beyond m p) n ≤ 4 * cumul w (n/2/2) * p n := by
  let u := fun i => if 2*i ≤ n then w (i/2) else 0
  have hu (i : ℕ) : 0 ≤ u i := by unfold u; split <;> simp [hw]
  have term (i : ℕ) (hi : i ≤ n) :
      beyond m p i * beyond m p (n-i) ≤ (u i + u (n-i)) * p n := by
    by_cases h : i ≤ m ∨ n-i ≤ m
    · rcases h with h | h
      · rw [beyond_zero h, zero_mul]
        exact mul_nonneg (add_nonneg (hu _) (hu _)) (hp _)
      · rw [beyond_zero h, mul_zero]
        exact mul_nonneg (add_nonneg (hu _) (hu _)) (hp _)
    push Not at h
    rw [beyond_eq h.1,beyond_eq h.2,add_mul]
    rcases le_or_gt (2*i) n with h' | h'
    · have t : u i = w (i/2) := if_pos h'
      rw [t]
      exact (ht i h.1 h').trans (le_add_of_nonneg_right (mul_nonneg (hu _) (hp _)))
    · have t : u (n-i) = w ((n-i)/2) := if_pos (by omega)
      rw [t]
      have a := ht (n-i) h.2 (by omega)
      rw [Nat.sub_sub_self hi, mul_comm (p (n-i))] at a
      exact a.trans (le_add_of_nonneg_left (mul_nonneg (hu _) (hp _)))
  have left : cumul u n ≤ 2*cumul w (n/2/2) := by
    have eq : cumul u n = cumul u (n/2) := by
      unfold cumul
      refine (sum_subset (range_mono (by omega : n/2+1 ≤ n+1)) ?_).symm
      intro i _ hi
      rw [mem_range] at hi
      exact if_neg (by omega)
    rw [eq,cumul,cumul,←double_sum]
    apply le_trans (b := ∑ i ∈ range (n/2+1), w (i/2))
    · exact sum_le_sum fun i _ => by unfold u; split <;> simp [hw]
    · exact sum_le_sum_of_subset_of_nonneg
        (range_mono (by omega : n/2+1 ≤ 2*(n/2/2+1))) (fun _ _ _ => hw _)
  unfold conv
  apply (sum_le_sum (fun i hi => term i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [← sum_mul,sum_add_distrib]
  have eq : ∑ i ∈ range (n+1), u (n-i) = cumul u n := by
    simpa only [Nat.add_sub_cancel,cumul] using sum_range_reflect u (n+1)
  rw [eq,show (∑ i ∈ range (n+1), u i) = cumul u n from rfl]
  exact mul_le_mul_of_nonneg_right (by linarith only [left]) (hp n)

theorem middle_of_small {p : Seq} (hp : ∀ i, 0 ≤ p i)
    (ha : Moments (fun i => p (2*i)))
    (hu : ∀ n, p n ≤ p (2*(n/2)))
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 0 < p n → p (2*(n/2)) ≤ C*p n)
    (hs : SmallTail (fun i => p (2*i))) : SmallMiddle p := by
  let a : Seq := fun i => p (2*i)
  obtain ⟨C,hC,h⟩ := hl
  let D := a 0 / a 1
  have dp : 0 < D := div_pos (ha.pos _) (ha.pos _)
  have next (i : ℕ) : a i ≤ D*a (i+1) := by
    rw [← div_le_iff₀ (ha.pos _)]
    exact (log_le_log_iff (div_pos (ha.pos _) (ha.pos _)) dp).mp
      (ha.slope (Nat.zero_le i))
  intro ε he
  obtain ⟨M,hM⟩ := (hs (ε/(4*(D*C))) (by positivity)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  filter_upwards [eventually_ge_atTop (2*M+2)] with m hm
  filter_upwards [h,eventually_ge_atTop (4*N)] with n hn hn' pn
  let j := n/2/2
  let w := beyond M (b a j)
  have hw (i : ℕ) : 0 ≤ w i := beyond_nonneg (fun i => (b_pos ha j i).le) _ i
  have hsum : cumul w j ≤ ε/(4*(D*C)) :=
    (cumul_mono hw (Nat.le_succ j)).trans (hN j (by unfold j;omega))
  let u := fun i => (D*C)*w i
  have hU : 4*cumul u j ≤ ε := by
    have eq : cumul u j = (D*C)*cumul w j := (mul_sum _ _ _).symm
    rw [eq]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4*(D*C))).mp hsum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hU pn.le)
  apply half_control hp (fun i => mul_nonneg (mul_pos dp hC).le (hw i))
  intro i him hi
  have t : p (n-i) ≤ D*a (n/2-i/2) := by
    refine (hu _).trans ((next _).trans (mul_le_mul_of_nonneg_left (ha.mono ?_) dp.le))
    omega
  have v : a (i/2)*a (n/2-i/2) ≤ b a j (i/2) * a (n/2) :=
    (times_bridge ha (show i/2 ≤ n/2 by omega)).2.trans
      (mul_le_mul_of_nonneg_right (b_le ha (show j ≤ n/2-i/2 by unfold j; omega) _) (ha.pos _).le)
  have x : p i * p (n-i) ≤ a (i/2) * (D*a (n/2-i/2)) :=
    mul_le_mul (hu i) t (hp _) (ha.pos _).le
  have y : a (n/2) ≤ C*p n := hn pn
  have z := v.trans (mul_le_mul_of_nonneg_left y (b_pos ha j (i/2)).le)
  change p i * p (n-i) ≤ D*C*beyond M (b a j) (i/2) * p n
  rw [beyond_eq (by omega : M < i/2)]
  linarith only [x,mul_le_mul_of_nonneg_left z dp.le]

end Tilt

end RandomWalks
