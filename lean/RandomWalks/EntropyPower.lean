import RandomWalks.EntropySeries
import RandomWalks.PowerAt

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! The entropy consequence of a power bound on the cost of the largest atom. -/

variable {a : ℝ}

lemma power_scale (ha : 0 < a) (hu : a < 1/2) :
    1 < growth a 2 ∧ growth a 2 ^ 2 < 2 := by
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  unfold growth
  rw [one_lt_exp_iff,←exp_nat_mul,←lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
  norm_num
  exact ⟨by positivity,by nlinarith⟩

lemma growth_blocks (hu : a < 1/2) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (h : growth (a/(1-a)) n ≤ k) (j : ℕ) :
    growth a (k*2^j*n) ≤ k * growth a 2 ^ j := by
  have hk' : (0:ℝ) < k := by positivity
  have ha1 : 0 < 1-a := by linarith
  have hl := (le_log_iff_exp_le hk').mpr h
  rw [div_mul_eq_mul_div,div_le_iff₀ ha1] at hl
  unfold growth
  rw [←exp_nat_mul,←exp_log hk',←exp_add,exp_le_exp]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul hk'.ne' (by positivity),log_pow]
  linarith

variable {G : Type*} [Group G] (μ : Law G)

/-- Finite-support power estimate, without symmetry. -/
theorem entropy_power (ha : 0 < a) (hu : a < 1/2)
    (h : ∀ᶠ m : ℕ in atTop, μ.cost m ≤ growth a m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (μ.walk n).entropy ≤ C * growth (a/(1-a)) n := by
  let L := growth a 2
  obtain ⟨hL,h2⟩ := power_scale ha hu
  have hl : 0 < L := one_pos.trans hL
  have hd : 0 < 1 - L^2/2 := by unfold L; linarith
  let C := 3 + 6*L/(1-L^2/2)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  obtain ⟨m0,hm⟩ := eventually_atTop.1 (h.and (growth.log_add_one ha))
  filter_upwards [eventually_ge_atTop m0,eventually_ge_atTop 1] with n h0 hn
  let k := ⌈growth (a/(1-a)) n⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (growth.pos _ _)
  have hk' : (0:ℝ) < k := by positivity
  have hge : growth (a/(1-a)) n ≤ k := Nat.le_ceil _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : 1 ≤ growth (a/(1-a)) n := by
    have h' : 0 < 1-a := by linarith
    exact one_le_exp_iff.mpr (mul_nonneg (by positivity) (log_nonneg hn'))
  have hk2 : (k:ℝ) ≤ 2 * growth (a/(1-a)) n := by
    have he : (k:ℝ) < growth (a/(1-a)) n + 1 := Nat.ceil_lt_add_one (growth.pos _ _).le
    linarith
  have htime (j : ℕ) : m0 ≤ k*2^j*n :=
    h0.trans (Nat.le_mul_of_pos_left n (by positivity))
  have hlog (j : ℕ) : log ((k*2^j : ℕ):ℝ) ≤ k*L^j := by
    apply le_trans _ (growth_blocks hu hk hn hge j)
    apply le_trans _ (hm _ (htime j)).2
    exact log_le_log (by positivity)
      ((show ((k*2^j:ℕ):ℝ) ≤ ((k*2^j*n:ℕ):ℝ) by
        exact_mod_cast Nat.le_mul_of_pos_right (k*2^j) hn).trans (by linarith))
  have hcost (j : ℕ) : μ.cost (k*2^j*n) ≤ k*L^j :=
    (hm _ (htime j)).1.trans (growth_blocks hu hk hn hge j)
  have hh := μ.entropy_series hn hk hL h2
    (fun j => one_le_mul_of_one_le_of_one_le (hg.trans hge) (one_le_pow₀ hL.le)) hlog hcost
  calc
    _ ≤ _ := hh
    _ = C*k := by
      change 3*k + (6*L*(k:ℝ)^2/k)/(1-L^2/2) = C*k
      unfold C
      field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hk2 hc.le]

end RandomWalks.Law
