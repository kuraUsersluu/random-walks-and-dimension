import RandomWalks.ObservationInfo

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (f : G → Y)

def average (n : ℕ) := (∑ i ∈ range n, I μ f i)/(n:ℝ)

lemma I_le_average {n : ℕ} (hn : 1 ≤ n) : I μ f (n-1) ≤ average μ f n := by
  rw [average,le_div_iff₀ (by positivity)]
  have h := sum_le_sum (s := range n) (f := fun _ => I μ f (n-1)) (g := I μ f)
    (fun i hi => I_anti μ f (by have := mem_range.mp hi; omega))
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using h

theorem average_anti : AntitoneOn (average μ f) (Set.Ici 1) := by
  intro m hm n hn0 hmn
  clear hn0
  change 1 ≤ m at hm
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hn := hm.trans hmn
    have hp : I μ f n ≤ average μ f n :=
      (I_anti μ f (Nat.sub_le _ _)).trans (I_le_average μ f hn)
    apply le_trans _ ih
    rw [average,le_div_iff₀ (by positivity)] at hp
    rw [average,average,sum_range_succ,Nat.cast_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

def pos (n : ℕ) (p : List G) := max (Z μ f n p) 0

def moment (n : ℕ) := μ.pathAvg n (fun p => pos μ f n p ^ 2)

def variance (n : ℕ) :=
  μ.pathAvg n (fun p => (pos μ f n p - μ.pathAvg n (pos μ f n))^2)

lemma pos_mean (n : ℕ) : average μ f n ≤ μ.pathAvg n (pos μ f n) := by
  rw [average,←mean_Z]
  exact path_mono μ fun p _ => le_max_left _ _

lemma variance_eq (n : ℕ) :
    variance μ f n = moment μ f n - μ.pathAvg n (pos μ f n)^2 := by
  unfold variance moment
  simp only [sub_sq,path_add,path_sub,path_mul,path_smul,path_const]
  ring

lemma independent (n : ℕ) :
    μ.pathAvg n (fun p => μ.pathAvg n (fun q =>
      ((pos μ f n p + pos μ f n q)/2)^2)) = moment μ f n - variance μ f n / 2 := by
  rw [variance_eq]
  unfold moment
  simp only [div_pow,add_sq,path_div,path_add,path_const,path_mul,path_smul]
  ring

lemma excess_sq {x w b n d : ℝ} (hn : 0 < n) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hx : x ≤ b) (hd : 2*n*(x-w) ≤ d) :
    (max x 0)^2 ≤ w^2+b/n*exp d := by
  rcases le_or_gt x w with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le h hw) 2
  rw [max_eq_left (hw.trans h.le)]
  have h₁ : 2*n*(x-w) ≤ exp d := by linarith [add_one_le_exp d]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg hb hn.le)
  rw [show b/n*(2*n*(x-w)) = 2*b*(x-w) by field_simp] at h₂
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2*b-x-w by linarith)]

lemma score_scale {n : ℕ} (hn : 1 ≤ n) (p : List G) :
    n * Z μ f n p = score (observed μ f) n p :=
  mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

lemma moment_compare {b : ℝ} (h0 : 0 ≤ b)
    (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {p q : List G} (hp : Valid μ n p) (hq : Valid μ n q) :
    pos μ f (n+n) (p++q)^2 ≤ ((pos μ f n p+pos μ f n q)/2)^2 +
      b/n * exp (score (observed μ f) (n+n) (p++q) -
        (score (observed μ f) n p + score (observed μ f) n q)) := by
  have hw (r : List G) : 0 ≤ pos μ f n r := le_max_right _ _
  refine excess_sq (by positivity) (div_nonneg (add_nonneg (hw p) (hw q)) (by norm_num))
    h0 (Z_le μ f hb (by omega) (hp.append hq)) ?_
  have hs := score_scale μ f (show 1 ≤ n+n by omega) (p++q)
  rw [Nat.cast_add] at hs
  have hz (r : List G) : score (observed μ f) n r ≤ n * pos μ f n r := by
    rw [←score_scale μ f hn]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  linarith [hz p,hz q]

end RandomWalks.Law.Observation
