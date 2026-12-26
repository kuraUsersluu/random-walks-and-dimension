import RandomWalks.EndShell

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Count possible crossed levels for a fixed path, then average. -/

variable {G : Type*} [Group G] {μ : Law G} {d : WordLength G}
  {n m B : ℕ}

/-- The probability at a later time controls the expected maximum up to
the earlier horizon, with the actual mean of its largest step. -/
theorem Symmetric.ball_jump (hμ : μ.Symmetric) (hn : n ≤ m) (r : ℕ) :
    μ.ballProb d m r * μ.maxMean d n ≤
      4*(r:ℝ) + μ.meanStepMax d n + μ.drift d 1 := by
  obtain ⟨b,hb⟩ := (μ.supp.finite_toSet.image d.len).bddAbove
  have hstep : ∀ x ∈ μ.supp, d.len x ≤ b := fun x hx => hb (Set.mem_image_of_mem _ hx)
  rw [maxMean_eq_sum hstep,mul_sum]
  calc
    _ ≤ ∑ R ∈ range (n*b), ((μ.steps n).tensor μ).avg
          (fun p => pathShell d (2*r) R 0 1 p.1 p.2) := by
        refine sum_le_sum fun R _ => ?_
        exact hμ.shell_at_crossing hn (by simp [d.at_one]) (by simp [d.at_one]) r
    _ ≤ ((μ.steps n).tensor μ).avg
          (fun p => 2*((2*r:ℕ):ℝ)+largestStep d p.1 + d.len p.2) := by
        rw [←avg_finite_sum]
        exact avg_mono _ fun p _ => sum_pathShell d _ _ _ _
    _ = _ := by
        rw [tensor_avg,←stepMean]
        simp only [avg_add,avg_const,meanStepMax]
        push_cast
        ring

theorem Symmetric.ball_largest (hμ : μ.Symmetric) (hn : n ≤ m) (r : ℕ) :
    μ.ballProb d m r * μ.maxMean d n ≤ 4*(r:ℝ)+2*μ.meanStepMax d n := by
  by_cases h : 0 < n
  · linarith only [μ.first_step_le d n h,hμ.ball_jump (d := d) hn r]
  · obtain rfl := Nat.eq_zero_of_not_pos h
    simp [maxMean,meanStepMax,steps_zero,maxAt,d.at_one,largestStep]

theorem Symmetric.ball_maxMean (hμ : μ.Symmetric) (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    (hn : n ≤ m) (r : ℕ) :
    μ.ballProb d m r * μ.maxMean d n ≤ 4*(r:ℝ)+2*B := by
  linarith only [μ.meanStepMax_le d hb n,hμ.ball_largest (d := d) hn r]

theorem Symmetric.ball_drift (hμ : μ.Symmetric) (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    (hn : n ≤ m) (r : ℕ) :
    μ.ballProb d m r * μ.drift d n ≤ 4*(r:ℝ)+2*B :=
  (mul_le_mul_of_nonneg_left (μ.drift_le_maxMean d n)
    (μ.ballProb_nn d m r)).trans (hμ.ball_maxMean hb hn r)

/-- A lower bound for the mean from the upper half of a median test. -/
lemma median_lower {r : ℕ} (h : 1/2 ≤ (μ.walk n).avg
    (fun x => if r ≤ d.len x then 1 else 0)) : (r:ℝ)/2 ≤ μ.drift d n := by
  calc
    _ = (1:ℝ)/2*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [←avg_mul]
      apply avg_mono
      intro x _
      dsimp
      split
      · rename_i h
        rw [one_mul]
        exact_mod_cast h
      · rw [zero_mul]; positivity

theorem Symmetric.median_bounds (hμ : μ.Symmetric) (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    {r : ℕ} (hlo : 1/2 ≤ μ.ballProb d n r) (hhi : 1/2 ≤ (μ.walk n).avg
    (fun x => if r ≤ d.len x then 1 else 0)) :
    (r:ℝ)/2 ≤ μ.drift d n ∧ μ.drift d n ≤ μ.maxMean d n ∧
      μ.maxMean d n ≤ 8*(r:ℝ)+4*B := by
  refine ⟨median_lower hhi, μ.drift_le_maxMean d n, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hlo (μ.maxMean_nn d n),
    hμ.ball_maxMean hb (le_refl n) r]

end RandomWalks.Law
