import RandomWalks.FiniteLaw

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

variable (ν : Law G)

open scoped Classical
def ends := (μ.supp ×ˢ ν.supp).image (fun p : G × G => p.1 * p.2)

def prob (g : G) := μ.avg (fun x => ν.w (x⁻¹ * g))

lemma pair_mem {x y : G} (hx : x ∈ μ.supp) (hy : y ∈ ν.supp) : x*y ∈ μ.ends ν :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma pair_le {x : G} (hx : x ∈ μ.supp) (y : G) :
    μ.w x * ν.w y ≤ μ.prob ν (x*y) := by
  have h := μ.weight_le (f := fun z => ν.w (z⁻¹ * (x*y))) (fun _ _ => ν.nonneg _) hx
  simpa only [inv_mul_cancel_left] using h

lemma prob_pos {g : G} (h : g ∈ μ.ends ν) : 0 < μ.prob ν g := by
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  exact lt_of_lt_of_le (mul_pos (μ.pos x hx) (ν.pos y hy)) (μ.pair_le ν hx y)

lemma prob_off {g : G} (h : g ∉ μ.ends ν) : μ.prob ν g = 0 := by
  refine (μ.avg_congr (g := fun _ => 0) ?_).trans (μ.avg_const _)
  intro x hx
  apply ν.off
  intro hy
  apply h
  simpa only [mul_inv_cancel_left] using μ.pair_mem ν hx hy

lemma pair_sum (f : G → ℝ) :
    (∑ g ∈ μ.ends ν, μ.prob ν g * f g) =
      μ.avg (fun x => ν.avg (fun y => f (x*y))) := by
  classical
  simp only [prob,avg,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [←mul_sum]
  congr 1
  let S := ν.supp.image (x * ·)
  have hs : S ⊆ μ.ends ν := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact μ.pair_mem ν hx hy
  have hz (g : G) (_ : g ∈ μ.ends ν) (hg : g ∉ S) : ν.w (x⁻¹*g)*f g = 0 := by
    rw [ν.off,zero_mul]
    exact fun hy => hg (mem_image.mpr ⟨x⁻¹*g,hy,mul_inv_cancel_left _ _⟩)
  rw [←sum_subset hs hz]
  unfold S
  rw [sum_image]
  · simp only [inv_mul_cancel_left]
  · exact fun _ _ _ _ he => mul_left_cancel he

/-- The law of the ordered product of independent samples. -/
def prod : Law G where
  supp := μ.ends ν
  w := μ.prob ν
  pos _ := μ.prob_pos ν
  off _ := μ.prob_off ν
  total := by simpa only [mul_one,avg_const] using μ.pair_sum ν (fun _ => 1)

lemma prod_avg (f : G → ℝ) :
    (μ.prod ν).avg f = μ.avg (fun x => ν.avg (fun y => f (x*y))) :=
  μ.pair_sum ν f

lemma prod_w (g : G) : (μ.prod ν).w g = μ.avg (fun x => ν.w (x⁻¹ * g)) := rfl

omit [Group G] in
lemma mass_ext {M N : Law G} (h : ∀ f, M.avg f = N.avg f) : M = N := by
  classical
  have hw : M.w = N.w := funext fun x => by
    simpa only [test] using h (fun y => if y = x then 1 else 0)
  have hs : M.supp = N.supp := Finset.ext fun x => by rw [M.mem,N.mem,hw]
  cases M
  cases N
  congr

lemma prod_assoc (η : Law G) : (μ.prod ν).prod η = μ.prod (ν.prod η) := by
  apply mass_ext
  intro f
  simp only [prod_avg,mul_assoc]

open scoped Classical in
def unit (G : Type*) [Group G] : Law G where
  supp := {1}
  w x := if x = 1 then 1 else 0
  pos := by simp
  off := by simp
  total := by simp

lemma unit_avg (f : G → ℝ) : (unit G).avg f = f 1 := by simp [avg,unit]

def walk : ℕ → Law G
  | 0 => unit G
  | n+1 => μ.prod (walk n)

lemma walk_one : μ.walk 1 = μ := by
  apply mass_ext
  intro f
  simp only [walk,prod_avg,unit_avg,mul_one]

lemma blocks (m n : ℕ) : μ.walk (m+n) = (μ.walk m).prod (μ.walk n) := by
  induction m with
  | zero =>
    apply mass_ext
    intro f
    simp only [Nat.zero_add,walk,prod_avg,unit_avg,one_mul]
  | succ m ih => rw [Nat.succ_add,walk,ih,walk,prod_assoc]

end RandomWalks.Law
