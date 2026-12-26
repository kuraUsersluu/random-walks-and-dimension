import RandomWalks.LiftWeights
import RandomWalks.PowerAt

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! A single triangle supplies returns at every large time. -/
variable {G : Type*} [Group G] {μ : Law G} {D : ℕ}

def allCost (μ : Law G) (n : ℕ) := (μ.walk n).info 1

lemma Simple.parity (hs : μ.Simple D) {n : ℕ} (hn : 3 ≤ n) :
    0 < (μ.walk n).w 1 ∧
    μ.allCost n ≤ μ.evenCost n + μ.allCost 3 := by
  have h := hs.symm
  have hp : 0 < (μ.walk 3).w 1 := (μ.walk 3).pos 1 hs.triangle
  have hb : 0 ≤ μ.allCost 3 := info_nonneg _ hs.triangle
  have he : Even n ∨ Odd n := Nat.even_or_odd _
  rcases he with h1|h1
  · obtain ⟨k,hk⟩ := h1
    have heq : n = 2*k := by omega
    have hle := h.evenCost_mono (show k ≤ n by omega)
    have he' : μ.allCost n = μ.evenCost k := by rw [heq]; rfl
    exact ⟨by rw [heq]; exact h.return_pos _,by linarith⟩
  · let k := (n-3)/2
    have heq : n = 2*k+3 := by
      obtain ⟨j,hj⟩ := h1
      unfold k
      omega
    have hmem : (1:G) ∈ (μ.walk (2*k)).supp :=
      (mem _).mpr (h.return_pos k)
    have hu := (μ.walk (2*k)).prod_info (μ.walk 3) hmem hs.triangle
    rw [one_mul,←blocks,←heq] at hu
    have hl := h.evenCost_mono (show k ≤ n by omega)
    constructor
    · rw [heq,←mem]
      simpa only [one_mul] using reach_mul hmem hs.triangle
    · exact hu.trans (add_le_add_left hl _)

lemma Simple.cost_bound (hs : μ.Simple D) {n : ℕ} (hn : 3 ≤ n) :
    μ.evenCost n ≤ 3 * μ.allCost n := by
  let k := n/2
  have hp := (hs.parity hn).1
  have hle : μ.evenCost k ≤ μ.allCost n :=
    neg_le_neg (log_le_log hp (hs.symm.after_even (show 2*k ≤ n by unfold k; omega) 1))
  calc
    _ ≤ μ.evenCost (3*k) := hs.symm.evenCost_mono (by unfold k; omega)
    _ ≤ (↑(3:ℕ) : ℝ) * μ.evenCost k := hs.symm.evenCost_mul _ _
    _ ≤ _ := by push_cast; linarith

lemma Simple.all_times (h : μ.Simple D) {γ : ℝ} (hg : PowerAt μ.evenCost γ) :
    (∀ᶠ n : ℕ in atTop, 0 < (μ.walk n).w 1) ∧ PowerAt μ.allCost γ := by
  constructor
  · exact (eventually_ge_atTop 3).mono (fun _ hn => (h.parity hn).1)
  apply hg.transfer (C := 3) (D := 1) (B := 0) (A := μ.allCost 3) (by norm_num) (by norm_num)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    simpa using h.cost_bound hn
  · filter_upwards [eventually_ge_atTop 3] with n hn
    simpa using (h.parity hn).2

end RandomWalks.Law
