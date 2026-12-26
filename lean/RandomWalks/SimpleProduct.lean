import RandomWalks.WalkExponents
import RandomWalks.SimpleReturn

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! The two-factor product lemma for speed, entropy and return probability. -/
namespace WordLength

variable {G H : Type*} [Group G] [Group H]

/-- A finite subset of the word ball witnesses each exponential lower bound. -/
def Exponential (d : WordLength G) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ S : Finset G,
    c^n ≤ (S.card : ℝ) ∧ ∀ g ∈ S, d.len g ≤ n

lemma Exponential.pair {d : WordLength G} (h : d.Exponential) (b : WordLength H) :
    (d.pair b).Exponential := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨S,hs,hb⟩ := hn
  refine ⟨S ×ˢ {1},?_,?_⟩
  · simpa only [card_product,card_singleton,mul_one] using hs
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hy' : y = 1 := mem_singleton.mp hy
    change d.len x + b.len y ≤ n
    rw [hy',b.at_one,add_zero]
    exact hb x hx

end WordLength

namespace Law
variable {G H : Type*} [Group G] [Group H]
  {μ : Law G} {ν : Law H} {d : WordLength G} {e : WordLength H}
  {α β γ a b c : ℝ} {D E : ℕ}

def tagCount (D E : ℕ) := 2*((2*D)*(2*E))

abbrev ProductGroup (G H : Type*) (D E : ℕ) :=
  (G × H) × Tags (tagCount D E)

def productLength (d : WordLength G) (e : WordLength H) (D E : ℕ) :
    WordLength (ProductGroup G H D E) :=
  (d.pair e).pair (WordLength.bounded _)

lemma product_growth (hd : d.Exponential) (e : WordLength H) (D E : ℕ) :
    (productLength d e D E).Exponential := (hd.pair e).pair _

def productWeights (w : Weights μ D) (v : Weights ν E) :
    Weights (μ.lazyStep.tensor ν.lazyStep) (tagCount D E) :=
  (w.lazy.tensor v.lazy).scaled 2 (by norm_num)

def simpleProduct (w : Weights μ D) (v : Weights ν E) : Law (ProductGroup G H D E) :=
  (productWeights w v).lifted

/-- Independent lazy laws are exactly the projection of the simple walk. -/
theorem project_product (w : Weights μ D) (v : Weights ν E) (n : ℕ) :
    ((simpleProduct w v).walk n).first =
      (μ.lazyStep.walk n).tensor (ν.lazyStep.walk n) := by
  rw [←first_walk,simpleProduct,Weights.lifted_first,tensor_walk]

theorem product_simple (w : Weights μ D) (v : Weights ν E)
    (hm : μ.Symmetric) (hn : ν.Symmetric) (hg : μ.Generates) (hk : ν.Generates) :
    (simpleProduct w v).Simple (16*D*E) := by
  rw [show 16*D*E = 2 * tagCount D E by unfold tagCount; ring]
  apply Weights.simple
  · exact tensor_symm _ _ hm.lazy_symm hn.lazy_symm
  · exact tensor_gen _ _ hg.lazy_gen hk.lazy_gen μ.lazy_one ν.lazy_one
  · change 2 ≤ 2*(w.lazy.count 1 * v.lazy.count 1)
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos w.lazy_pos v.lazy_pos)

/-- The output is uniform and loopless, generates the product and has a triangle.
No positivity of the step masses at the two identities is required. -/
theorem product_exponents (w : Weights μ D) (v : Weights ν E)
    (hm : μ.Symmetric) (hn : ν.Symmetric) (hg : μ.Generates) (hk : ν.Generates)
    (hf : μ.Exponents d α β γ) (ht : ν.Exponents e a b c) :
    let ρ := simpleProduct w v
    ρ.Simple (16*D*E) ∧
    ρ.Exponents (productLength d e D E) (max α a) (max β b) (max γ c) ∧
    (∀ᶠ n : ℕ in atTop, 0 < (ρ.walk n).w 1) ∧
    PowerAt ρ.allCost (max γ c) := by
  let ρ := simpleProduct w v
  have hs : ρ.Simple (16*D*E) := product_simple w v hm hn hg hk
  have hy : ρ.first = μ.lazyStep.tensor ν.lazyStep := (productWeights w v).lifted_first
  have hx : ρ.Exponents (productLength d e D E) (max α a) (max β b) (max γ c) := by
    apply Exponents.extension _ hs.symm
    · rw [hy]
      exact tensor_symm _ _ hm.lazy_symm hn.lazy_symm
    · rw [hy]
      exact (hf.lazy_walk hm).pair (ht.lazy_walk hn) hm.lazy_symm hn.lazy_symm
  exact ⟨hs,hx,hs.all_times hx.cost⟩
end Law

end RandomWalks
