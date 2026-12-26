import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Finset Real
open scoped BigOperators
noncomputable section

namespace RandomWalks

/-- A finite support probability law on an arbitrary space. -/
structure Law (G : Type*) where
  supp : Finset G
  w : G → ℝ
  pos : ∀ x ∈ supp, 0 < w x
  off : ∀ x, x ∉ supp → w x = 0
  total : ∑ x ∈ supp, w x = 1

namespace Law
variable {G : Type*} (μ : Law G)

def avg (f : G → ℝ) : ℝ := ∑ x ∈ μ.supp, μ.w x * f x

lemma nonempty : μ.supp.Nonempty := by
  by_contra he
  have h := μ.total
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h
  exact zero_ne_one h

lemma nonneg (x : G) : 0 ≤ μ.w x := by
  by_cases h : x ∈ μ.supp
  · exact (μ.pos x h).le
  · rw [μ.off x h]

lemma mem {x : G} : x ∈ μ.supp ↔ 0 < μ.w x := by
  refine ⟨μ.pos _,fun h => ?_⟩
  by_contra hm
  exact h.ne' (μ.off x hm)

lemma weigh (s : Finset G) : (∑ y ∈ s, μ.w y) ≤ 1 := by
  classical
  calc
    _ = ∑ y ∈ s ∩ μ.supp, μ.w y := by
      symm
      exact sum_subset inter_subset_left (fun y hy h => μ.off y (fun h' => h (mem_inter.mpr ⟨hy,h'⟩)))
    _ ≤ ∑ y ∈ μ.supp, μ.w y :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun y _ _ => μ.nonneg y)
    _ = 1 := μ.total

lemma le_one (x : G) : μ.w x ≤ 1 := by
  simpa using μ.weigh {x}

lemma avg_const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg,←sum_mul,μ.total,one_mul]

lemma avg_add (f g : G → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (f g : G → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_smul (a : ℝ) (f : G → ℝ) : μ.avg (fun x => a * f x) = a * μ.avg f := by
  simp only [avg,mul_sum,mul_left_comm a]

lemma avg_mul (f : G → ℝ) (a : ℝ) : μ.avg (fun x => f x * a) = μ.avg f * a := by
  simp only [avg,sum_mul,mul_assoc]

lemma avg_div (f : G → ℝ) (a : ℝ) : μ.avg (fun x => f x / a) = μ.avg f / a := by
  simp only [div_eq_mul_inv,avg_mul]

lemma avg_mono {f g : G → ℝ} (h : ∀ x ∈ μ.supp, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)

lemma avg_congr {f g : G → ℝ} (h : ∀ x ∈ μ.supp, f x = g x) : μ.avg f = μ.avg g :=
  le_antisymm (μ.avg_mono fun x hx => (h x hx).le) (μ.avg_mono fun x hx => (h x hx).ge)

lemma avg_le {f : G → ℝ} {a : ℝ} (h : ∀ x ∈ μ.supp, f x ≤ a) : μ.avg f ≤ a :=
  (μ.avg_mono (g := fun _ => a) h).trans_eq (μ.avg_const a)

lemma le_avg {f : G → ℝ} {a : ℝ} (h : ∀ x ∈ μ.supp, a ≤ f x) : a ≤ μ.avg f :=
  (μ.avg_const a).symm.le.trans (μ.avg_mono h)

lemma weight_le {f : G → ℝ} (h : ∀ x ∈ μ.supp, 0 ≤ f x)
    {x : G} (hx : x ∈ μ.supp) : μ.w x * f x ≤ μ.avg f :=
  single_le_sum (f := fun y => μ.w y * f y) (fun y hy => mul_nonneg (μ.nonneg y) (h y hy)) hx

lemma test (x : G) [DecidableEq G] : μ.avg (fun y => if y = x then 1 else 0) = μ.w x := by
  simp only [avg,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left_iff]
  exact fun hx => (μ.off x hx).symm

end Law
end RandomWalks
