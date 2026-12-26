import RandomWalks.LawTensor

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! A common denominator, with integer multiplicities. -/
variable {G H : Type*} {μ : Law G} {ν : Law H} {D E : ℕ}

structure Weights (μ : Law G) (D : ℕ) where
  pos : 0 < D
  count : G → ℕ
  mass : ∀ g, (count g : ℝ) = D * μ.w g

namespace Weights

variable (w : Weights μ D)

lemma bound (g : G) : w.count g ≤ D := by
  have h : (w.count g:ℝ) ≤ D := by
    rw [w.mass]
    exact mul_le_of_le_one_right (by positivity) (μ.le_one _)
  exact_mod_cast h

lemma count_pos {g : G} (h : g ∈ μ.supp) : 0 < w.count g := by
  have hd : (0:ℝ) < D := by exact_mod_cast w.pos
  have hp := mul_pos hd (μ.pos _ h)
  rw [←w.mass] at hp
  exact_mod_cast hp

lemma count_support {g : G} (h : 0 < w.count g) : g ∈ μ.supp := by
  by_contra hm
  have he := w.mass g
  rw [μ.off _ hm,mul_zero] at he
  exact (Nat.ne_of_lt h) (by exact_mod_cast he.symm)

lemma inv_eq [Group G] (hs : μ.Symmetric) (g : G) : w.count g⁻¹ = w.count g := by
  have he : (w.count g⁻¹:ℝ) = w.count g := by rw [w.mass,w.mass,hs g]
  exact_mod_cast he

def scaled (k : ℕ) (hk : 0 < k) : Weights μ (k*D) where
  pos := Nat.mul_pos hk w.pos
  count g := k * w.count g
  mass g := by push_cast; rw [w.mass,mul_assoc]

def tensor (v : Weights ν E) : Weights (μ.tensor ν) (D*E) where
  pos := Nat.mul_pos w.pos v.pos
  count x := w.count x.1 * v.count x.2
  mass x := by
    rcases x with ⟨g,h⟩
    simp only [Nat.cast_mul,w.mass,v.mass,tensor_w]
    ring

def lazy [Group G] : Weights μ.lazyStep (2*D) where
  pos := Nat.mul_pos (by norm_num) w.pos
  count g := (if g = 1 then D else 0) + w.count g
  mass g := by
    rw [lazyStep,half_w,Nat.cast_add,w.mass]
    by_cases h : g = 1
    · simp [unit,h]; ring
    · simp [unit,h]; ring

lemma lazy_pos [Group G] : 0 < w.lazy.count 1 :=
  w.lazy.count_pos (μ.lazy_one)

end Weights

/-- Uniform on a loopless symmetric generating set with a three-step loop. -/
structure Simple [Group G] (μ : Law G) (degree : ℕ) : Prop where
  symm : μ.Symmetric
  gen : μ.Generates
  no_loop : (1:G) ∉ μ.supp
  triangle : (1:G) ∈ (μ.walk 3).supp
  size : μ.supp.card = degree
  uniform : ∀ g ∈ μ.supp, μ.w g = 1 / degree

end RandomWalks.Law
