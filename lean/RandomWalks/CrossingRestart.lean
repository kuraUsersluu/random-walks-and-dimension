import RandomWalks.CrossingShell

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Restart at the first crossing. The same inequality for test functions
controls both the upper tail and the second moment of the maximum. -/

variable {G : Type*} [Group G] {μ : Law G} {d : WordLength G}
  {n N R B : ℕ}

lemma maxMean_mono (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (hn : n ≤ N) :
    μ.maxMean d n ≤ μ.maxMean d N := by
  rw [maxMean_eq_sum hb,maxMean_eq_sum hb]
  exact (sum_le_sum (fun i _ => μ.cross_mono d 1 i hn)).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_right _ hn))
      (fun i _ _ => μ.cross_nn d 1 N i))

/-- Test the excess over a level by any increasing function which vanishes
up to that level. The initial position is at most one jump beyond it. -/
lemma restart (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    {f : ℕ → ℝ} (hf : Monotone f) (hzero : ∀ i ≤ R, f i = 0)
    {C : ℝ} (hc : ∀ k ≤ N, (μ.steps k).avg
      (fun l => f (R+B+maxAt d 1 l)) ≤ C)
    (hn : n ≤ N) {x : G} (hx : d.len x ≤ R+B) :
    (μ.steps n).avg (fun l => f (maxAt d x l)) ≤ C * μ.cross d x n R := by
  induction n generalizing x with
  | zero =>
    rcases lt_or_ge R (d.len x) with h|h
    · rw [cross_reached _ _ h,mul_one]
      refine (avg_mono _ ?_).trans (hc _ hn)
      intro l _
      exact hf ((max_shift d x l).trans (Nat.add_le_add_right hx _))
    · rw [cross_zero _ _ h,mul_zero,steps_zero,maxAt,hzero _ h]
  | succ n ih =>
    rcases lt_or_ge R (d.len x) with h|h
    · rw [cross_reached _ _ h,mul_one]
      refine (avg_mono _ ?_).trans (hc _ hn)
      intro l _
      exact hf ((max_shift d x l).trans (Nat.add_le_add_right hx _))
    · rw [steps_succ,cross_succ _ _ h,←avg_smul]
      apply avg_mono
      intro y hy
      have hxy : d.len (x*y) ≤ R+B := (d.mul x y).trans (Nat.add_le_add h (hb y hy))
      refine le_trans (le_of_eq (avg_congr _ ?_)) (ih (by omega) hxy)
      intro l _
      rw [maxAt]
      rcases le_total (d.len x) (maxAt d (x*y) l) with h'|h'
      · rw [max_eq_right h']
      · rw [max_eq_left h',hzero _ h,hzero _ (h'.trans h)]

theorem cross_product (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (n R S : ℕ) :
    μ.cross d 1 n (R+B+S) ≤ μ.cross d 1 n S * μ.cross d 1 n R := by
  let f (j : ℕ) : ℝ := if R+B+S < j then 1 else 0
  have hf : Monotone f := by
    intro i j h
    unfold f
    split_ifs <;> first | omega | norm_num
  have hz : ∀ j ≤ R, f j = 0 := fun _ _ => if_neg (by omega)
  refine restart hb hf hz (N := n) ?_ le_rfl (by simp [d.at_one])
  intro k hk
  simpa only [cross,f,Nat.add_lt_add_iff_left] using μ.cross_mono d 1 S hk

lemma cross_markov (μ : Law G) (d : WordLength G) (n R : ℕ) :
    (R+1:ℝ) * μ.cross d 1 n R ≤ μ.maxMean d n := by
  unfold cross maxMean
  rw [←avg_smul]
  apply avg_mono
  intro l _
  dsimp
  split
  · rename_i h
    rw [mul_one]
    exact_mod_cast (show R+1 ≤ maxAt d 1 l from h)
  · simp

theorem cross_geometric (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    (h : 2 * μ.maxMean d n ≤ (R:ℝ)+1) (k : ℕ) :
    μ.cross d 1 n (k*(R+B)) ≤ (1/2:ℝ)^k := by
  induction k with
  | zero => rw [pow_zero]; exact cross_le _ _ _ _ _
  | succ k ih =>
    rw [Nat.succ_mul,add_comm, pow_succ]
    have hu : μ.cross d 1 n R ≤ 1/2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<R+1 by positivity)
      linarith only [h, μ.cross_markov d n R]
    exact (cross_product hb _ _ _).trans
      (mul_le_mul ih hu (μ.cross_nn _ _ _ _) (by positivity))

theorem Symmetric.ball_geometric (hμ : μ.Symmetric)
    (hb : ∀ x ∈ μ.supp, d.len x ≤ B) {r : ℕ}
    (h : 8*(r:ℝ)+4*B ≤ ((R:ℝ)+1)*μ.ballProb d n r)
    (hp : 0 < μ.ballProb d n r) (k : ℕ) :
    μ.cross d 1 n (k*(R+B)) ≤ (1/2:ℝ)^k := by
  apply cross_geometric hb
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hμ.ball_maxMean hb (le_refl n) r]


end RandomWalks.Law
