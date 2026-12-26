import RandomWalks.Posterior

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (ν : Law G)

/-- The conditional first factor estimate. The last argument is
the endpoint of the remaining product, including that factor. -/
def Fair (s r : G → G → ℝ) : Prop :=
  ∀ z ∈ (μ.prod ν).supp,
    μ.avg (fun x => μ.ratio ν x z * exp (log (s x z) - log (r x z))) ≤ 1

lemma fair_test {s r : G → G → ℝ} (h : Fair μ ν s r)
    (F : G → ℝ) (hp : ∀ z ∈ (μ.prod ν).supp, 0 ≤ F z) :
    μ.avg (fun x => ν.avg (fun y => exp (log (s x (x*y)) - log (r x (x*y))) * F (x*y))) ≤
      (μ.prod ν).avg F := by
  have he : μ.avg (fun x => ν.avg
      (fun y => exp (log (s x (x*y)) - log (r x (x*y))) * F (x*y))) =
      μ.avg (fun x => (μ.prod ν).avg (fun z => μ.ratio ν x z *
        (exp (log (s x z) - log (r x z)) * F z))) :=
    μ.avg_congr fun x hx => (μ.shift ν hx (fun z => exp (log (s x z)-log (r x z))*F z)).symm
  rw [he,μ.avg_comm (μ.prod ν) (fun x z => μ.ratio ν x z *
    (exp (log (s x z) - log (r x z)) * F z))]
  apply avg_mono
  intro z hz
  simp only [←mul_assoc,avg_mul]
  exact mul_le_of_le_one_left (hp z hz) (h z hz)

lemma fair_log {s r : G → G → ℝ} (h : Fair μ ν s r) :
    μ.avg (fun x => ν.avg (fun y => log (s x (x*y)))) ≤
    μ.avg (fun x => ν.avg (fun y => log (r x (x*y)))) := by
  have he := fair_test μ ν h (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one,avg_const] at he
  have hg : μ.avg (fun x => ν.avg (fun y => log (s x (x*y)) - log (r x (x*y)) + 1)) ≤ 1 :=
    le_trans (μ.avg_mono fun _ _ => ν.avg_mono fun _ _ => add_one_le_exp _) he
  simp only [avg_add,avg_sub,avg_const] at hg
  linarith

lemma fair_full (s : G → G → ℝ) (hp : ∀ x ∈ μ.supp, ∀ y ∈ ν.supp, 0 < s x (x*y))
    (hs : ∀ z, μ.avg (fun x => s x z) ≤ 1) (hn : ∀ x z, 0 ≤ s x z) :
    Fair μ ν s (μ.ratio ν) := by
  intro z hz
  apply le_trans _ (hs z)
  refine μ.avg_mono fun x hx => ?_
  by_cases hy : x⁻¹*z ∈ ν.supp
  · have he : x * (x⁻¹ * z) = z := mul_inv_cancel_left _ _
    have hp' := hp x hx _ hy
    have hr := μ.ratio_pos ν hx hy
    rw [he] at hp' hr
    rw [exp_sub,exp_log hp',exp_log hr,mul_div_cancel₀ _ hr.ne']
  · rw [ratio,ν.off _ hy,zero_div,zero_mul]
    exact hn _ _

variable (f : G → Y)

lemma fair_coarse (s : Y → G → ℝ)
    (hp : ∀ x ∈ μ.supp, ∀ y ∈ ν.supp, 0 < s (f x) (x*y))
    (hs : ∀ z, μ.avg (fun x => s (f x) z) ≤ 1) (hn : ∀ a z, 0 ≤ s a z) :
    Fair μ ν (fun x => s (f x)) (fun x => likelihood μ f ν (f x)) := by
  intro z _
  let g := fun a => s a z / likelihood μ f ν a z
  apply le_trans _ (hs z)
  calc
    _ = μ.avg (fun x => μ.ratio ν x z * g (f x)) := by
      apply avg_congr
      intro x hx
      by_cases hy : x⁻¹*z ∈ ν.supp
      · have he : x * (x⁻¹ * z) = z := mul_inv_cancel_left _ _
        have hp' := hp x hx _ hy
        have hr := likelihood_pos μ f ν hx hy
        rw [he] at hp' hr
        rw [exp_sub,exp_log hp',exp_log hr]
      · rw [ratio,ν.off _ hy,zero_div,zero_mul,zero_mul]
    _ = _ := coarse μ f ν z g
    _ ≤ _ := by
      apply avg_mono
      intro x _
      unfold g
      by_cases he : likelihood μ f ν (f x) z = 0
      · rw [he,zero_mul]
        exact hn _ _
      · rw [mul_div_cancel₀ _ he]

end RandomWalks.Law.Observation
