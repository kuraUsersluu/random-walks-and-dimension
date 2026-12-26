import RandomWalks.UnitWalk

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Dimension

variable {u v : Seq}

lemma summable_compare (hu : ∀ n, 0 ≤ u n)
    (h : ∀ᶠ n in atTop, u n ≤ v n) (hv : Summable v) : Summable u := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  exact (summable_nat_add_iff k).mp (Summable.of_nonneg_of_le
    (fun n => hu (n+k)) (fun n => hk (n+k) (by omega)) ((summable_nat_add_iff k).mpr hv))

/-- The even return terms at dyadic times, weighted by the length
of the following interval. -/
def dyadic (u : Seq) (j : ℕ) : ℝ := (2:ℝ)^j * u (2^j)

lemma interval (hm : ∀ i j, 1 ≤ i → i ≤ j → u j ≤ u i) (j : ℕ) :
    dyadic u (j+1) ≤ 2*(∑ i ∈ Ico (2^j) (2^(j+1)), u i) ∧
    (∑ i ∈ Ico (2^j) (2^(j+1)), u i) ≤ dyadic u j := by
  have e : (Ico (2^j) (2^(j+1)) : Finset ℕ).card = 2^j := by
    rw [Nat.card_Ico,pow_succ]; omega
  have lo := sum_le_sum (s := Ico (2^j) (2^(j+1)))
    (fun i hi => hm i (2^(j+1)) ((Nat.one_le_pow _ _ (by norm_num)).trans (mem_Ico.mp hi).1)
      (mem_Ico.mp hi).2.le)
  have up := sum_le_sum (s := Ico (2^j) (2^(j+1)))
    (fun i hi => hm (2^j) i (Nat.one_le_pow _ _ (by norm_num)) (mem_Ico.mp hi).1)
  rw [sum_const,e,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at lo up
  exact ⟨by rw [dyadic,pow_succ]; linarith only [lo],up⟩

theorem condensation (hu : ∀ i, 0 ≤ u i) (hm : ∀ i j, 1 ≤ i → i ≤ j → u j ≤ u i) :
    Summable u ↔ Summable (dyadic u) := by
  have hpos (j : ℕ) : 0 ≤ dyadic u j := mul_nonneg (by positivity) (hu _)
  have hs (n : ℕ) :
      (∑ j ∈ range n, dyadic u (j+1)) ≤ 2*∑ i ∈ range (2^n), u i ∧
      (∑ i ∈ range (2^n), u i) ≤ u 0 + ∑ j ∈ range n, dyadic u j := by
    induction n with
    | zero => simp [hu]
    | succ n ih =>
      have he : (2:ℕ)^n ≤ 2^(n+1) := by rw [pow_succ]; omega
      rw [sum_range_succ,←sum_range_add_sum_Ico u he,sum_range_succ]
      exact ⟨by linarith only [ih.1,(interval hm n).1],
        by linarith only [ih.2,(interval hm n).2]⟩
  constructor
  · intro h
    apply (summable_nat_add_iff 1).mp
    exact summable_of_sum_range_le (fun j => hpos _) (c := 2*∑' i, u i)
      (fun n => (hs n).1.trans (mul_le_mul_of_nonneg_left
        (h.sum_le_tsum _ (fun i _ => hu i)) (by norm_num)))
  · intro h
    apply summable_of_sum_range_le hu (c := u 0 + ∑' j, dyadic u j)
    intro n
    apply le_trans _ ((hs n).2.trans (add_le_add le_rfl (h.sum_le_tsum _ (fun j _ => hpos j))))
    exact sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le) (fun i _ _ => hu i)

def decay (b : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-b)

lemma decay_nonneg (b : ℝ) (n : ℕ) : 0 ≤ decay b n := by unfold decay; positivity

lemma decay_pos (b : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < decay b n := by unfold decay; positivity

lemma dyadic_power (b : ℝ) (j : ℕ) :
    dyadic (decay b) j = exp ((1-b)*log 2)^j := by
  rw [dyadic,decay,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_def_of_pos (by positivity),
    log_pow,←exp_nat_mul]
  have e : (2:ℝ)^j = exp ((j:ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [e,←exp_add]
  congr 1
  ring

theorem summable_decay (b : ℝ) : Summable (decay b) ↔ 1 < b := by
  by_cases hb : 0 ≤ b
  · have h : ∀ i j, 1 ≤ i → i ≤ j → decay b j ≤ decay b i := by
      intro i j hi hij
      exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (i:ℝ))
        (Nat.cast_le.mpr hij) (neg_nonpos.mpr hb)
    rw [condensation (decay_nonneg b) h,funext (dyadic_power b),
      summable_geometric_iff_norm_lt_one,Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    have hp := log_pos (by norm_num : (1:ℝ) < 2)
    have e : (1-b)*log 2 < 0*log 2 ↔ 1-b < 0 := mul_lt_mul_iff_left₀ hp
    simpa only [zero_mul,sub_neg] using e
  · refine iff_of_false (fun h => ?_) (by linarith)
    obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop 1).and
      (h.tendsto_atTop_zero.eventually_lt_const zero_lt_one)).exists
    exact ht.not_ge (one_le_rpow (by exact_mod_cast hn) (by linarith))

end Dimension
end RandomWalks
