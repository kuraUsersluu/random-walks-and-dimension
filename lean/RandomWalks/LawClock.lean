import RandomWalks.LawReflection

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Binomial time as an explicit mixture index. -/

lemma in_image {U V : Type*} {ρ : Law U} {f : U → V} {y : V}
    (h : y ∈ (ρ.image f).supp) : ∃ x ∈ ρ.supp, f x = y := mem_image.mp h

def clock : ℕ → Law ℕ
  | 0 => {supp := {0}, w := fun i => if i = 0 then 1 else 0
          pos := by simp, off := by simp, total := by simp}
  | n+1 => (clock n).half ((clock n).image Nat.succ)

lemma clock_zero (f : ℕ → ℝ) : (clock 0).avg f = f 0 := by simp [clock,avg]

lemma clock_add (n : ℕ) (f : ℕ → ℝ) :
    (clock (n+1)).avg f =
      ((clock n).avg f + (clock n).avg (fun j => f (j+1)))/2 := by
  rw [clock,half_avg,image_avg]

lemma clock_bound {n j : ℕ} (h : j ∈ (clock n).supp) : j ≤ n := by
  induction n generalizing j with
  | zero => simpa [clock] using h
  | succ n ih =>
    rw [mem,clock,half_w] at h
    by_cases ha : j ∈ (clock n).supp
    · exact Nat.le_succ_of_le (ih ha)
    rw [(clock n).off j ha] at h
    have h' : j ∈ ((clock n).image Nat.succ).supp := (mem _).mpr (by linarith)
    obtain ⟨i,hi,rfl⟩ := in_image h'
    exact Nat.succ_le_succ (ih hi)

lemma clock_entropy (n : ℕ) : (clock n).entropy ≤ log (n+1) := by
  have h : (clock n).supp ⊆ range (n+1) := fun _ hx => mem_range.mpr (Nat.lt_succ_of_le (clock_bound hx))
  refine (clock n).entropy_card.trans (log_le_log ?_ ?_)
  · exact_mod_cast card_pos.mpr (clock n).nonempty
  · have ht := card_le_card h
    rw [card_range] at ht
    exact_mod_cast ht

lemma clock_reverse (n : ℕ) (f : ℕ → ℝ) :
    (clock n).avg (fun j => f (n-j)) = (clock n).avg f := by
  induction n generalizing f with
  | zero => simp only [clock_zero, Nat.sub_self]
  | succ n ih =>
    rw [clock_add,clock_add]
    have h : (clock n).avg (fun j => f (n+1-j)) =
        (clock n).avg (fun j => f (j+1)) := by
      refine Eq.trans ?_ (ih (fun j => f (j+1)))
      refine avg_congr _ fun j hj => ?_
      have := clock_bound hj
      congr 1
      omega
    simp only [h, Nat.succ_sub_succ_eq_sub, ih,add_comm]

lemma clock_subadd {f : ℕ → ℝ} (h : ∀ j k, f (j+k) ≤ f j + f k) (n : ℕ) :
    f n ≤ 2 * (clock n).avg f := by
  have h' : f n ≤ (clock n).avg (fun j => f j + f (n-j)) :=
    (clock n).le_avg fun j hj => by simpa [Nat.add_sub_of_le (clock_bound hj)] using h j (n-j)
  rw [avg_add, clock_reverse] at h'
  linarith

lemma clock_exp (n : ℕ) (t : ℝ) :
    (clock n).avg (fun j => exp (-(j*t))) = ((1 + exp (-t))/2)^n := by
  induction n with
  | zero => simp [clock_zero]
  | succ n ih =>
    rw [clock_add,pow_succ]
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_add,exp_add,avg_mul,ih]
    ring

lemma clock_even (n : ℕ) :
    (clock (n+1)).avg (fun j => if Even j then 1 else 0) = 1/2 := by
  rw [clock_add,←avg_add]
  have h : (fun j : ℕ => (if Even j then (1:ℝ) else 0) +
      (if Even (j+1) then 1 else 0)) = fun _ => 1 := by
    ext j
    simp only [Nat.even_add_one]
    by_cases hj : Even j <;> simp [hj]
  rw [h,avg_const]

variable {G : Type*} [Group G] (μ : Law G)

def lazyStep := (unit G).half μ

lemma lazy_avg (f : G → ℝ) :
    μ.lazyStep.avg f = (f 1 + μ.avg f)/2 := by rw [lazyStep,half_avg,unit_avg]

lemma lazy_clock (n : ℕ) :
    μ.lazyStep.walk n = (clock n).mixture μ.walk := by
  induction n with
  | zero =>
    apply mass_ext
    intro f
    rw [mixture_avg,clock_zero,walk,walk]
  | succ n ih =>
    rw [walk,ih]
    apply mass_ext
    intro f
    rw [prod_avg,lazy_avg,mixture_avg,mixture_avg,clock_add]
    simp only [mixture_avg,one_mul]
    rw [avg_exchange μ (clock n) (fun x j => (μ.walk j).avg (fun y => f (x*y)))]
    simp only [walk,prod_avg]

lemma lazy_time (n : ℕ) (f : G → ℝ) :
    (μ.lazyStep.walk n).avg f = (clock n).avg (fun j => (μ.walk j).avg f) := by
  rw [lazy_clock,mixture_avg]

lemma lazy_probs (n : ℕ) (x : G) :
    (μ.lazyStep.walk n).w x = (clock n).avg (fun j => (μ.walk j).w x) := by
  rw [lazy_clock]
  rfl

lemma lazy_entropy_lower (n : ℕ) :
    (μ.walk n).entropy ≤ 2 * (μ.lazyStep.walk n).entropy := by
  rw [lazy_clock]
  exact (clock_subadd (f := fun j => (μ.walk j).entropy) μ.entropy_subadd n).trans
    (mul_le_mul_of_nonneg_left (le_mixture_entropy _ _) (by norm_num))

lemma lazy_entropy_upper (n : ℕ) :
    (μ.lazyStep.walk n).entropy ≤ log (n+1) + (μ.walk n).entropy := by
  rw [lazy_clock]
  exact (mixture_entropy_le _ _).trans (add_le_add (clock_entropy _)
    ((clock n).avg_le (fun _ hj => μ.entropy_mono (clock_bound hj))))

end RandomWalks.Law
