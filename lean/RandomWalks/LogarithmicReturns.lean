import RandomWalks.PowerReturns
import RandomWalks.GammaMixture

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! At spectral dimension two, a gamma mixture gives exact logarithmic
corrections on both sides of the recurrence threshold. -/

def logReturn (a : ℝ) (n : ℕ) : ℝ :=
  (1 + log (1+(n:ℝ)))^(-a) / ((n:ℝ)+1)

lemma logReturn_eq (a : ℝ) (n : ℕ) :
    logReturn a n = 1 / ((1+(n:ℝ)) * (1 + log (1+(n:ℝ)))^a) := by
  have h : 0 ≤ log (1+(n:ℝ)) := log_nonneg (by simp)
  rw [logReturn,rpow_neg (by positivity),add_comm (n:ℝ)]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

lemma logReturn_anti {a : ℝ} (ha : 0 < a) : Antitone (logReturn a) := by
  intro m n hmn
  have hm : 0 ≤ log (1+(m:ℝ)) := log_nonneg (by simp)
  have hn : 0 ≤ log (1+(n:ℝ)) := log_nonneg (by simp)
  have h : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hlog : 1 + log (1+(m:ℝ)) ≤ 1 + log (1+(n:ℝ)) :=
    add_le_add le_rfl (log_le_log (by positivity) (by linarith))
  unfold logReturn
  exact div_le_div₀ (by positivity)
    (rpow_le_rpow_of_nonpos (by positivity) hlog (neg_nonpos.mpr ha.le))
    (by positivity) (by linarith)

lemma logReturn_profile {a : ℝ} (ha : 0 < a) :
    Dimension.LogProfile (Dimension.evenPart (logReturn a)) a := by
  refine ⟨(2:ℝ)^(-a)/3,1,by positivity,one_pos,?_⟩
  filter_upwards [Dimension.log_scale.eventually (eventually_ge_atTop (1+log 3)),
    eventually_ge_atTop 2] with n hlog hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hp := log_pos hn'
  have hl : log n ≤ 1 + log (1+2*(n:ℝ)) := by
    linarith [log_le_log (by positivity : (0:ℝ) < n) (by linarith : (n:ℝ) ≤ 1+2*n)]
  have hu : 1 + log (1+2*(n:ℝ)) ≤ 2*log n := by
    have h := log_le_log (by positivity : (0:ℝ) < 1+2*n)
      (by linarith : (1:ℝ)+2*n ≤ 3*n)
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith
  have hlo := rpow_le_rpow_of_nonpos (hp.trans_le hl) hu (neg_nonpos.mpr ha.le)
  have hhi := rpow_le_rpow_of_nonpos hp hl (neg_nonpos.mpr ha.le)
  have hpos : 0 ≤ (log n)^(-a) := by positivity
  rw [Real.mul_rpow (by norm_num) hp.le] at hlo
  simp only [Dimension.evenPart,logReturn,Nat.cast_mul,Nat.cast_ofNat,one_mul]
  constructor
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by norm_num) (by positivity)]
    have h := mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℝ) ≤ 3*n)
    have h' := mul_le_mul_of_nonneg_left
      (by linarith : (2:ℝ)*n+1 ≤ 3*n)
      (by positivity : 0 ≤ (2:ℝ)^(-a)*(log n)^(-a))
    linarith only [h,h']
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg n)
    have h' := mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) ≤ 2*n+1) hpos
    linarith only [h,h']

theorem logarithmic_returns {a : ℝ} (ha : 0 < a) :
    ∃ K : Counting.Kernel ℤ, IsWalk K ∧ (∀ k, 0 < K.q 0 k) ∧
      (∀ n : ℕ, K.power n 0 0 = 1 / ((1+(n:ℝ)) * (1 + log (1+(n:ℝ)))^a)) ∧
      Dimension.Spectral (fun n => K.power n 0 0) 2 ∧
      Summable (K.first 0) ∧ ((∑' n, K.first 0 n) = 1 ↔ a ≤ 1) := by
  letI := gammaMixture_probability ha
  have ht := gammaMixture_exp_top ha
  obtain ⟨K,hK,_,hfull,he⟩ := hausdorff_walk (μ := gammaMixture a)
    (X := fun y => exp (-y)) (by fun_prop) (gammaMixture_exp_mem _)
    (fun t h => (ht t h).trans_le (measure_mono fun _ hw => hw.1))
  have he' : (fun n => K.power n 0 0) = logReturn a := by
    funext n
    rw [he,gammaMixture_exp_moment ha,logReturn]
  have hm : Antitone (fun n => K.power n 0 0) := he'.symm ▸ logReturn_anti ha
  have h := K.renewal 0
  have hp (i : ℕ) : K.power i 0 0 ≤ 1 := (hm (Nat.zero_le i)).trans_eq h.initial
  have hc : Dimension.LogProfile (Dimension.evenPart (fun n => K.power n 0 0)) a := by
    rw [he']
    exact logReturn_profile ha
  obtain ⟨hd,hr⟩ := Dimension.critical_return h hp (fun i => hm (Nat.le_succ _))
    (fun _ _ hmn => hm (Nat.mul_le_mul_left 2 hmn)) hc
  exact ⟨K,hK,hfull ht,fun n => (congrFun he' n).trans (logReturn_eq a n),
    hd,(h.first_total hp).1,hr⟩

end RandomWalks.IntegerWalk
