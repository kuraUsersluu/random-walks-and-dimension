import RandomWalks.InformationTail

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Sum the losses from truncating endpoint information at geometric thresholds. -/
variable {G : Type*} [Group G] (μ : Law G)

theorem entropy_series {n k : ℕ} {A L : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 1 < L) (hs : L^2 < 2)
    (ha : ∀ j : ℕ, 1 ≤ A*L^j)
    (hl : ∀ j : ℕ, log ((k*2^j : ℕ) : ℝ) ≤ A*L^j)
    (hc : ∀ j : ℕ, μ.cost (k*2^j*n) ≤ A*L^j) :
    (μ.walk n).entropy ≤ 3*A + (6*L*A^2/k) / (1-L^2/2) := by
  have hL0 : 0 < L := lt_trans one_pos hL
  have ha' : 0 < A := by simpa using (one_pos.trans_le (ha 0))
  have hk' : (0:ℝ) < k := by positivity
  have hs' : 0 < 1-L^2/2 := by linarith
  let F := fun j : ℕ => (μ.walk n).capped (3*(A*L^j))
  have hd (j : ℕ) : F (j+1) - F j ≤ 6*L*A^2/k * (L^2/2)^j := by
    apply (μ.capped_step hn (by positivity) (ha j) (hl j) (hc j)
      (show 0 ≤ 3*(A*L^(j+1)) by positivity)).trans_eq
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,div_pow,←pow_mul,mul_comm 2 j,pow_mul]
    field_simp
    ring
  obtain ⟨b,hb,hm⟩ := (μ.walk n).entropy_bdd
  obtain ⟨J,hJ⟩ := (tendsto_pow_atTop_atTop_of_one_lt hL).eventually
    (eventually_ge_atTop (b / (3*A))) |>.exists
  have he : F J = (μ.walk n).entropy := by
    apply capped_eq
    intro x hx
    exact (hm x hx).trans (by linarith [(div_le_iff₀ (by positivity : 0 < 3*A)).mp hJ])
  have h := sum_le_sum (s := range J) (fun j _ => hd j)
  rw [sum_range_sub,he,←mul_sum] at h
  have h0 : F 0 ≤ 3*A := by simpa [F] using (μ.walk n).capped_le (3*A)
  have hu : ∑ j ∈ range J, (L^2/2)^j ≤ 1 / (1-L^2/2) := by
    rw [le_div_iff₀ hs']
    linarith [geom_sum_mul (L^2/2) J,show 0 ≤ (L^2/2)^J by positivity]
  have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 6*L*A^2/k)
  rw [mul_one_div] at hu'
  linarith

end RandomWalks.Law
