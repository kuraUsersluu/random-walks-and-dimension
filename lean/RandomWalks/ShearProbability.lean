import RandomWalks.ShearCount

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {q : ℕ} (g : F → Fin q → Aut F) (h : Fin q → Aut F)
  {R : Type*} [Field R] [Algebra R F]
  (V : Submodule R (Plane F)) (U : Fin q → Submodule R (Plane F))
  [Finite F]

theorem exact_bound (hR : Nat.card R = 2) :
    Fields.chance (Bad h V U g) ≤
      2*(2:ℝ)^(finrank R V + ∑ i, finrank R (U i)) / Nat.card F := by
  have hg := count g h V U
  have hd : Nat.card (Input V U) = 2^(finrank R V + ∑ i, finrank R (U i)) := by
    rw [Fields.card_dim R (Input V U),hR]
    unfold Input
    rw [finrank_prod,finrank_pi_fintype]
  rw [hd,←mul_assoc,mul_comm _ 2] at hg
  have h₀ : (0:ℝ) < Nat.card (F × (Fin q → F)) := by exact_mod_cast Nat.card_pos
  have h₁ : (0:ℝ) < Nat.card F := by exact_mod_cast Nat.card_pos
  rw [Fields.chance,div_le_div_iff₀ h₀ h₁]
  exact_mod_cast hg

/-- A common uniform direction and one fresh uniform shear parameter
per separation suffice. The direction is sampled only once. -/
theorem direct_sum (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : 2*(finrank R V + ∑ i, finrank R (U i)) ≤ d) :
    Fields.chance (Bad h V U g) ≤ (2:ℝ)^((1:ℝ)-d/2) := by
  apply le_trans (exact_bound g h V U hR)
  have hk : ((finrank R V + ∑ i, finrank R (U i) : ℕ):ℝ) ≤ (d:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hd
  rw [show (1:ℝ)-d/2 = (1+(d:ℝ)/2)-d by ring,
    rpow_sub (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),rpow_one,
    rpow_natCast,hF,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hk

end RandomWalks.Shears
