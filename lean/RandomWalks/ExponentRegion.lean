import RandomWalks.SimpleProduct

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Realization by two walks, conditional on the two families of factors. -/

/-- A single positive denominator is used for every member of a family. -/
def Factor (D : ℕ) (α β γ : ℝ) : Prop :=
  ∃ (G : Type) (_ : Group G) (d : WordLength G) (μ : Law G),
    d.Exponential ∧ μ.Symmetric ∧ μ.Generates ∧ Nonempty (Weights μ D) ∧
    μ.Exponents d α β γ

/-- Word growth, a simple nonbipartite walk, and the power at all large times. -/
def Realized (D : ℕ) (α β γ : ℝ) : Prop :=
  ∃ (G : Type) (_ : Group G) (d : WordLength G) (μ : Law G),
    d.Exponential ∧ μ.Simple D ∧ μ.Exponents d α β γ ∧
    (∀ᶠ n : ℕ in atTop, 0 < (μ.walk n).w 1) ∧ PowerAt μ.allCost γ

variable {D E : ℕ} {α β γ a b c : ℝ}

theorem Factor.pair (h : Factor D α β γ) (k : Factor E a b c) :
    Realized (16*D*E) (max α a) (max β b) (max γ c) := by
  obtain ⟨G,iG,d,μ,hd,hm,hg,⟨w⟩,hf⟩ := h
  obtain ⟨H,iH,e,ν,_,hn,hk,⟨v⟩,ht⟩ := k
  exact ⟨ProductGroup G H D E, inferInstance, productLength d e D E,
    simpleProduct w v, product_growth hd _ _ _, product_exponents w v hm hn hg hk hf ht⟩

/-- A single value of the speed parameter fixes both of the other exponents
of the speed factor. -/
def speedEntropy (α : ℝ) := max (1/2) (2*α-1)

theorem realize (hβ : 1/2 ≤ β) (ha : β ≤ α) (ha' : α ≤ (1+β)/2)
    (hg : β/(1+β) ≤ γ)
    (equal : Factor D β β γ)
    (speed : Factor E α (speedEntropy α) (speedEntropy α / (1 + speedEntropy α))) :
    Realized (16*D*E) α β γ := by
  have hb : speedEntropy α ≤ β := max_le hβ (by linarith)
  have hb' : 1/2 ≤ speedEntropy α := le_max_left _ _
  have hc : speedEntropy α / (1+speedEntropy α) ≤ γ := by
    apply le_trans _ hg
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  simpa only [max_eq_right ha, max_eq_left hb, max_eq_left hc] using equal.pair speed

/-- In the sufficiency direction of the region theorem the degree is chosen
before the triple. The two hypotheses are precisely the factor inputs. -/
theorem common_degree
    (equal : ∃ D, ∀ β γ : ℝ, 1/2 ≤ β → β ≤ 1 → β/(1+β) ≤ γ → γ ≤ β →
      Factor D β β γ)
    (speed : ∃ E, ∀ α : ℝ, 1/2 ≤ α → α ≤ 1 →
      Factor E α (speedEntropy α) (speedEntropy α / (1 + speedEntropy α))) :
    ∃ J, ∀ α β γ : ℝ, 1/2 ≤ β → β ≤ 1 → β ≤ α → α ≤ (1+β)/2 →
      β/(1+β) ≤ γ → γ ≤ β → Realized J α β γ := by
  obtain ⟨D,hd⟩ := equal
  obtain ⟨E,he⟩ := speed
  refine ⟨16*D*E,fun α β γ hβ hβ' ha ha' hg hg' => ?_⟩
  exact realize hβ ha ha' hg (hd β γ hβ hβ' hg hg') (he α (hβ.trans ha) (by linarith))

/-- An explicit open box in the feasible region. -/
theorem open_box {J : ℕ}
    (family : ∀ α β γ : ℝ, 1/2 ≤ β → β ≤ 1 → β ≤ α → α ≤ (1+β)/2 →
      β/(1+β) ≤ γ → γ ≤ β → Realized J α β γ)
    (hα : 7/10 < α ∧ α < 4/5) (hβ : 3/5 < β ∧ β < 7/10)
    (hγ : 1/2 < γ ∧ γ < 3/5) : Realized J α β γ := by
  apply family <;> try linarith [hα.1,hα.2,hβ.1,hβ.2,hγ.1,hγ.2]
  apply le_trans _ hγ.1.le
  rw [div_le_iff₀ (by linarith [hβ.1])]
  linarith [hβ.2]

end RandomWalks.Law
