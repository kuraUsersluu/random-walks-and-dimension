import RandomWalks.ObservationPaths

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (f : G → Y) (ν : Law G)

/-- Probability of observing a given value of the first increment
conditioned on the endpoint of the product. -/
def post (a : Y) (z : G) := μ.avg (fun x => if f x = a then μ.ratio ν x z else 0)

def likelihood (a : Y) (z : G) := post μ f ν a z / (μ.image f).w a

lemma post_nonneg (a : Y) (z : G) : 0 ≤ post μ f ν a z := by
  apply le_avg
  intro x _
  split
  · exact μ.ratio_nonneg _ _ _
  · exact le_rfl

lemma post_pos {x y : G} (hx : x ∈ μ.supp) (hy : y ∈ ν.supp) :
    0 < post μ f ν (f x) (x*y) := by
  let h := fun t => if f t = f x then μ.ratio ν t (x*y) else 0
  have hn (t : G) (_ : t ∈ μ.supp) : 0 ≤ h t := by
    unfold h
    split
    · exact μ.ratio_nonneg _ _ _
    · exact le_rfl
  have h₁ : h x = μ.ratio ν x (x*y) := if_pos rfl
  exact lt_of_lt_of_le (mul_pos (μ.pos _ hx)
    (h₁.symm ▸ μ.ratio_pos ν hx hy : 0 < h x)) (μ.weight_le hn hx)

lemma posterior_sum (z : G) (g : Y → ℝ) :
    ∑ a ∈ (μ.image f).supp, post μ f ν a z * g a =
      μ.avg (fun x => μ.ratio ν x z * g (f x)) := by
  simp only [post,avg,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h : f x ∈ (μ.image f).supp := mem_image_of_mem f hx
  simp [mul_assoc,ite_mul,mul_ite,h]

lemma ratio_total (z : G) : μ.avg (fun x => μ.ratio ν x z) =
    (μ.prod ν).w z / (μ.prod ν).w z := by
  simp only [ratio,avg_div,prod_w]

lemma post_total {z : G} (hz : z ∈ (μ.prod ν).supp) :
    (∑ a ∈ (μ.image f).supp, post μ f ν a z) = 1 := by
  have h := posterior_sum μ f ν z (fun _ => 1)
  simpa only [mul_one,ratio_total,div_self ((μ.prod ν).pos z hz).ne'] using h

lemma post_le_one (a : Y) (z : G) : post μ f ν a z ≤ 1 := by
  have h : post μ f ν a z ≤ μ.avg (fun x => μ.ratio ν x z) := by
    apply avg_mono
    intro x _
    split
    · exact le_rfl
    · exact μ.ratio_nonneg _ _ _
  rw [ratio_total] at h
  by_cases he : (μ.prod ν).w z = 0
  · simpa [he] using h.trans (by simp [he] : (μ.prod ν).w z / (μ.prod ν).w z ≤ 1)
  · exact h.trans_eq (div_self he)

lemma likelihood_nonneg (a : Y) (z : G) : 0 ≤ likelihood μ f ν a z :=
  div_nonneg (post_nonneg _ _ _ _ _) ((μ.image f).nonneg _)

lemma likelihood_pos {x y : G} (hx : x ∈ μ.supp) (hy : y ∈ ν.supp) :
    0 < likelihood μ f ν (f x) (x*y) :=
  div_pos (post_pos μ f ν hx hy) ((μ.image f).pos _ (mem_image_of_mem f hx))

lemma coarse (z : G) (g : Y → ℝ) :
    μ.avg (fun x => μ.ratio ν x z * g (f x)) =
      μ.avg (fun x => likelihood μ f ν (f x) z * g (f x)) := by
  rw [←posterior_sum,←μ.image_avg f (fun a => likelihood μ f ν a z * g a)]
  exact sum_congr rfl fun a ha => by
    rw [←mul_assoc,likelihood,mul_div_cancel₀ _ ((μ.image f).pos _ ha).ne']

lemma likelihood_total (z : G) : μ.avg (fun x => likelihood μ f ν (f x) z) ≤ 1 := by
  have h := coarse μ f ν z (fun _ => 1)
  simp only [mul_one,ratio_total] at h
  rw [←h]
  by_cases he : (μ.prod ν).w z = 0
  · simp [he]
  · exact (div_self he).le

/-- Finite Bayes formula tested against an arbitrary function
of the observed value and the endpoint. -/
lemma posterior_identity (g : Y → G → ℝ) :
    (μ.prod ν).avg (fun z => ∑ a ∈ (μ.image f).supp, post μ f ν a z * g a z) =
      μ.avg (fun x => ν.avg (fun y => g (f x) (x*y))) := by
  have h (z : G) := posterior_sum μ f ν z (fun a => g a z)
  simp only [h]
  rw [(μ.prod ν).avg_comm μ (fun z x => μ.ratio ν x z * g (f x) z)]
  exact μ.avg_congr fun x hx => μ.shift ν hx (g (f x))

end RandomWalks.Law.Observation
