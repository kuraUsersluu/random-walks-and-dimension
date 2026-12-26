import RandomWalks.LawTensor

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! The finite law of ordered step lists, with the maximum over all prefixes. -/

variable {G : Type*} (μ : Law G)

/-- Every step prepended to the list is independent with law μ. -/
def steps : ℕ → Law (List G)
  | 0 => μ.image (fun _ => [])
  | n+1 => (μ.tensor (steps n)).image (fun p => p.1 :: p.2)

lemma steps_zero (f : List G → ℝ) : (μ.steps 0).avg f = f [] := by
  rw [steps,image_avg,avg_const]

lemma steps_succ (n : ℕ) (f : List G → ℝ) :
    (μ.steps (n+1)).avg f =
      μ.avg (fun y => (μ.steps n).avg (fun l => f (y::l))) := by
  rw [steps,image_avg,tensor_avg]

variable [Group G] (d : WordLength G)

lemma steps_walk (n : ℕ) (f : G → ℝ) :
    (μ.steps n).avg (fun l => f l.prod) = (μ.walk n).avg f := by
  induction n generalizing f with
  | zero => rw [steps_zero,walk,unit_avg,List.prod_nil]
  | succ n ih =>
    rw [steps_succ,walk,prod_avg]
    refine avg_congr _ fun y _ => ?_
    simpa only [List.prod_cons] using ih (fun z => f (y*z))

/-- Maximum word length along a path started at x, including both ends. -/
def maxAt (x : G) : List G → ℕ
  | [] => d.len x
  | y::l => max (d.len x) (maxAt (x*y) l)

lemma start_le_max (x : G) (l : List G) : d.len x ≤ maxAt d x l := by
  cases l with
  | nil => exact le_rfl
  | cons y l => rw [maxAt]; exact le_max_left _ _

lemma last_le_max (x : G) (l : List G) : d.len (x*l.prod) ≤ maxAt d x l := by
  induction l generalizing x with
  | nil => simp [maxAt]
  | cons y l ih =>
    rw [maxAt,List.prod_cons,←mul_assoc]
    exact le_max_of_le_right (ih _)

lemma max_left_mul (x z : G) (l : List G) :
    maxAt d (x*z) l ≤ d.len x + maxAt d z l := by
  induction l generalizing z with
  | nil => exact d.mul x z
  | cons y l ih =>
    rw [maxAt,maxAt,mul_assoc]
    have := ih (z*y)
    have := d.mul x z
    omega

lemma max_shift (x : G) (l : List G) :
    maxAt d x l ≤ d.len x + maxAt d 1 l := by
  simpa only [mul_one] using max_left_mul d x 1 l

def cross (x : G) (n R : ℕ) : ℝ :=
  (μ.steps n).avg (fun l => if R < maxAt d x l then 1 else 0)

lemma cross_nn (x : G) (n R : ℕ) : 0 ≤ μ.cross d x n R :=
  le_avg _ (by intro l _; split <;> simp)

lemma cross_le (x : G) (n R : ℕ) : μ.cross d x n R ≤ 1 :=
  avg_le _ (by intro l _; split <;> simp)

lemma cross_reached {x : G} {R : ℕ} (h : R < d.len x) (n : ℕ) :
    μ.cross d x n R = 1 := by
  unfold cross
  simp only [if_pos (h.trans_le (start_le_max d x _)),avg_const]

lemma cross_zero {x : G} {R : ℕ} (h : d.len x ≤ R) :
    μ.cross d x 0 R = 0 := by
  simp [cross,steps_zero,maxAt,not_lt.mpr h]

lemma cross_succ {x : G} {R : ℕ} (h : d.len x ≤ R) (n : ℕ) :
    μ.cross d x (n+1) R = μ.avg (fun y => μ.cross d (x*y) n R) := by
  simp [cross,steps_succ,maxAt,not_lt.mpr h]

lemma cross_mono (x : G) (R : ℕ) : Monotone (fun n => μ.cross d x n R) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases h : d.len x ≤ R
    · rw [cross_zero _ _ h]
      exact cross_nn _ _ _ _ _
    · rw [cross_reached _ _ (lt_of_not_ge h),cross_reached _ _ (lt_of_not_ge h)]
  | succ n ih =>
    by_cases h : d.len x ≤ R
    · rw [cross_succ _ _ h,cross_succ _ _ h]
      exact avg_mono _ fun y _ => ih _
    · rw [cross_reached _ _ (lt_of_not_ge h),cross_reached _ _ (lt_of_not_ge h)]

def maxMean (n : ℕ) := (μ.steps n).avg (fun l => (maxAt d 1 l : ℝ))

lemma maxMean_nn (n : ℕ) : 0 ≤ μ.maxMean d n :=
  le_avg _ (by intros; positivity)

lemma drift_le_maxMean (n : ℕ) : μ.drift d n ≤ μ.maxMean d n := by
  unfold drift
  rw [← steps_walk]
  apply avg_mono
  intro l _
  have h := last_le_max d 1 l
  rw [one_mul] at h
  exact_mod_cast h

variable {μ d} {B : ℕ}

lemma maxAt_bound (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (x : G) (n : ℕ)
    (l : List G) (hl : l ∈ (μ.steps n).supp) :
    maxAt d x l ≤ d.len x + n*B := by
  induction n generalizing l x with
  | zero =>
    rw [steps] at hl
    obtain ⟨y,_,rfl⟩ := in_image hl
    simp [maxAt]
  | succ n ih =>
    rw [steps] at hl
    obtain ⟨⟨y,l⟩,hm,rfl⟩ := in_image hl
    obtain ⟨hy,hl⟩ := mem_product.mp hm
    change maxAt d x (y::l) ≤ _
    rw [maxAt,Nat.succ_mul]
    have := ih (x*y) l hl
    have := d.mul x y
    have := hb y hy
    omega

lemma avg_finite_sum {U V : Type*} (M : Law U) (S : Finset V) (f : U → V → ℝ) :
    M.avg (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, M.avg (fun x => f x i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma count_lower {m n : ℕ} (h : m ≤ n) :
    (∑ i ∈ range n, if i < m then (1:ℝ) else 0) = m := by
  rw [← sum_filter,show (range n).filter (fun i => i < m) = range m by
    ext i; simp; omega]
  simp

lemma maxMean_eq_sum (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (n : ℕ) :
    μ.maxMean d n = ∑ R ∈ range (n*B), μ.cross d 1 n R := by
  unfold cross maxMean
  rw [←avg_finite_sum]
  apply avg_congr
  intro l hl
  have h := maxAt_bound hb 1 n l hl
  rw [d.at_one,zero_add] at h
  exact (count_lower h).symm

end RandomWalks.Law
