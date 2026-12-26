import RandomWalks.LawClock

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Return cost at a binomial time. The lower estimate also covers exponential decay. -/
variable {G : Type*} [Group G] {μ : Law G}

lemma Symmetric.lazy_symm (h : μ.Symmetric) : μ.lazyStep.Symmetric := by
  intro x
  rw [lazyStep,half_w,half_w, h x]
  simp [unit]

lemma lazy_one (μ : Law G) : (1:G) ∈ μ.lazyStep.supp := by
  rw [mem,lazyStep,half_w]
  have h : (unit G).w 1 = 1 := by simp [unit]
  rw [h]
  linarith [μ.nonneg 1]

lemma lazy_mem {x : G} (hx : x ∈ μ.supp) : x ∈ μ.lazyStep.supp := by
  rw [mem,lazyStep,half_w]
  linarith [μ.pos _ hx, (unit G).nonneg x]

lemma Generates.lazy_gen (h : μ.Generates) : μ.lazyStep.Generates := by
  intro x
  refine gen_induction h (P := fun y => ∃ n, y ∈ (μ.lazyStep.walk n).supp)
    ⟨0,one_reach _⟩ ?_ x
  rintro a ha b ⟨n,hn⟩
  obtain ⟨m,hm⟩ := sub_reach (lazy_mem ha)
  exact ⟨_,reach_mul hm hn⟩

lemma Symmetric.lazy_even_ge (h : μ.Symmetric) {n : ℕ} (hn : 1 ≤ n) :
    (μ.walk (2*n)).w 1 / 2 ≤ (μ.lazyStep.walk (2*n)).w 1 := by
  have hc : (clock (2*n)).avg (fun j => if Even j then 1 else 0) = 1/2 := by
    have hp : 2*n = (2*n-1)+1 := by omega
    rw [hp,clock_even]
  rw [lazy_probs,div_eq_mul_one_div, ←hc,←avg_smul]
  refine avg_mono _ fun j hj => ?_
  have hj' := clock_bound hj
  by_cases he : Even j
  · rw [if_pos he,mul_one]
    obtain ⟨m,hm⟩ := he
    have e : j = 2*m := by omega
    rw [e]
    exact h.even_anti (show m ≤ n by omega)
  rw [if_neg he,mul_zero]
  exact nonneg _ _

lemma Symmetric.lazy_cost_upper (h : μ.Symmetric) {n : ℕ} (hn : 1 ≤ n) :
    μ.lazyStep.evenCost n ≤ μ.evenCost n + log 2 := by
  have ht := log_le_log (div_pos (h.return_pos n) (by norm_num)) (h.lazy_even_ge hn)
  rw [log_div (h.return_pos n).ne' (by norm_num)] at ht
  unfold evenCost info
  linarith

lemma Symmetric.exponential_cap (h : μ.Symmetric) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 4*(n:ℝ)*t = μ.evenCost n) (ht0 : 0 ≤ t)
    {j : ℕ} (hj : j ≤ 2*n) :
    (μ.walk j).w 1 ≤ exp t * exp (-(j*t)) := by
  let m := j/2
  have hm : 2*m ≤ j := by unfold m; omega
  have hu : m ≤ n := by omega
  have hj' : (j:ℝ) ≤ 2*m+1 := by
    exact_mod_cast (show j ≤ 2*m+1 by unfold m; omega)
  have hb : 2*m*t ≤ μ.evenCost m := by
    by_cases hp : 0 < m
    · have hc := h.evenCost_scale hp hu
      rw [←ht] at hc
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n by positivity)
      linarith
    · simp only [Nat.eq_zero_of_not_pos hp,Nat.cast_zero,mul_zero,zero_mul]
      exact h.evenCost_nonneg _
  have he : -μ.evenCost m ≤ t + -(j*t) := by
    linarith [mul_le_mul_of_nonneg_right hj' ht0]
  rw [←exp_add]
  apply (h.after_even hm 1).trans
  have h0 := exp_le_exp.mpr he
  unfold evenCost info at h0
  rwa [neg_neg,exp_log (h.return_pos m)] at h0

private lemma mgf_bound {t : ℝ} (ht : 0 ≤ t) :
    (1+exp (-t))/2 ≤ exp (-(t/(2*(1+t)))) := by
  have ha : exp (-t) ≤ 1/(1+t) := by
    rw [exp_neg, ←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [add_one_le_exp t]
  calc
    _ ≤ (1+1/(1+t))/2 := by linarith
    _ = -(t/(2*(1+t))) + 1 := by field_simp; ring
    _ ≤ _ := add_one_le_exp _

lemma Symmetric.lazy_cost_lower (h : μ.Symmetric) {n : ℕ} (hn : 1 ≤ n) :
    μ.evenCost n ≤ (4+μ.evenCost 1)*(μ.lazyStep.evenCost n + μ.evenCost 1) := by
  let t := μ.evenCost n / (4*(n:ℝ))
  have h0 := h.evenCost_nonneg n
  have h1 := h.evenCost_nonneg 1
  have ht : 4*(n:ℝ)*t = μ.evenCost n := by unfold t; field_simp
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : 4*t ≤ μ.evenCost 1 := by
    have hl := h.evenCost_mul 1 n
    rw [mul_one] at hl
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    linarith
  have ha : (μ.lazyStep.walk (2*n)).w 1 ≤
      exp (t + (2*n:ℝ) * -(t/(2*(1+t)))) := by
    calc
      _ = (clock (2*n)).avg (fun j => (μ.walk j).w 1) := μ.lazy_probs _ _
      _ ≤ (clock (2*n)).avg (fun j => exp t * exp (-(j*t))) :=
        avg_mono _ fun _ hj => h.exponential_cap hn ht ht0 (clock_bound hj)
      _ = exp t * ((1+exp (-t))/2)^(2*n) := by rw [avg_smul,clock_exp]
      _ ≤ exp t * (exp (-(t/(2*(1+t)))))^(2*n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mgf_bound ht0) _)
          (exp_pos _).le
      _ = _ := by rw [←exp_nat_mul,←exp_add]; push_cast; rfl
  have hl := log_le_log (h.lazy_symm.return_pos n) ha
  rw [log_exp] at hl
  have hd : μ.evenCost n ≤ 4*(1+t)*(μ.lazyStep.evenCost n+t) := by
    unfold evenCost info at *
    have he : 2*(n:ℝ)*(t/(2*(1+t))) ≤ -log ((μ.lazyStep.walk (2*n)).w 1)+t := by
      linarith
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at he
    linarith
  exact hd.trans (mul_le_mul (by linarith) (by linarith) (add_nonneg
    (h.lazy_symm.evenCost_nonneg _) ht0) (by positivity))

end RandomWalks.Law
