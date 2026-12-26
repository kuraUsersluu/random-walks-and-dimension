import RandomWalks.FieldSum

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {R F ι : Type*} [Field R] [Field F] [Algebra R F] [Fintype ι]
variable (V : Submodule R F) (U : ι → Submodule R F)

lemma card_dim (R E : Type*) [Field R] [AddCommGroup E] [Module R E] [Module.Finite R E] :
    Nat.card E = Nat.card R ^ finrank R E := by
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_congr (finBasis R E).equivFun.toEquiv

variable [Finite F]

lemma dimension :
    finrank R (V × ((i : ι) → U i)) = finrank R V + ∑ i, finrank R (U i) := by
  rw [finrank_prod,finrank_pi_fintype]

lemma direct_rank {a : ι → Fˣ} (ha : Function.Injective (combine V U a)) :
    finrank R (combine V U a).range = finrank R V + ∑ i, finrank R (U i) :=
  (LinearMap.finrank_range_of_inj ha).trans (dimension V U)

def badProbability : ℝ :=
  (Nat.card {a : ι → Fˣ // ¬Function.Injective (combine V U a)} : ℝ) /
    Nat.card (ι → Fˣ)

lemma exact_bound (hR : Nat.card R = 2) :
    badProbability V U ≤ (2:ℝ)^(finrank R V + ∑ i, finrank R (U i)) / Nat.card Fˣ := by
  have h := count V U
  rw [card_dim R (V × ((i : ι) → U i)),dimension,hR,Nat.mul_comm (Nat.card (ι → Fˣ))] at h
  unfold badProbability
  have ht : (0:ℝ) < Nat.card (ι → Fˣ) := by exact_mod_cast Nat.card_pos
  have hu : (0:ℝ) < Nat.card Fˣ := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ ht hu]
  exact_mod_cast h

/-- Under independent uniform nonzero multipliers, the probability
of failure of directness is at most 2^(1-d/2). -/
theorem direct_sum (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : 2 * (finrank R V + ∑ i, finrank R (U i)) ≤ d) :
    badProbability V U ≤ (2:ℝ)^((1:ℝ)-d/2) := by
  apply (exact_bound V U hR).trans
  let k := finrank R V + ∑ i, finrank R (U i)
  have hk : (k:ℝ) ≤ (d:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hd
  have hr : (2:ℝ)^k ≤ (2:ℝ)^((d:ℝ)/2) := by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hk
  have hu : 0 < Nat.card Fˣ := Nat.card_pos
  have hd' : (2:ℝ)^d ≤ 2 * Nat.card Fˣ := by
    have e : 2^d ≤ 2*Nat.card Fˣ := by
      rw [Nat.card_units,hF] at hu ⊢
      omega
    exact_mod_cast e
  have hp : (0:ℝ) < Nat.card Fˣ := by exact_mod_cast hu
  rw [show (1:ℝ)-d/2 = ((d:ℝ)/2+1)-d by ring,
    rpow_sub (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),rpow_one,rpow_natCast,
    div_le_div_iff₀ hp (by positivity)]
  change (2:ℝ)^k * (2:ℝ)^d ≤ _
  calc
    _ ≤ (2:ℝ)^((d:ℝ)/2) * (2*Nat.card Fˣ) := mul_le_mul hr hd' (by positivity) (by positivity)
    _ = _ := by ring

end RandomWalks.Fields
