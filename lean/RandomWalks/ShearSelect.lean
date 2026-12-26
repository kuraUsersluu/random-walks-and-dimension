import RandomWalks.ShearTest

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

open Fields

lemma chance_mono {A : Type*} [Finite A] {P Q : A → Prop} (h : ∀ a, P a → Q a) :
    chance P ≤ chance Q := by
  have hi : Function.Injective (fun a : {a // P a} => (⟨a.val,h _ a.property⟩ : {a // Q a})) :=
    fun _ _ he => Subtype.ext (congrArg (fun a : {a // Q a} => a.val) he)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective _ hi

variable {R κ : Type*} [Field R] [Algebra R F] [Fintype κ] [Finite F]

theorem Test.failure (B : Test R F κ)
    (hm : LinearIndependent R B.m) (hR : Nat.card R = 2)
    {d : ℕ} (hF : Nat.card F = 2^d) (hd : 2*B.n ≤ d) :
    chance B.fail ≤ (2:ℝ)^((1:ℝ)-d/2) := by
  let W := piece R B.v B.tag Set.univ
  refine le_trans (chance_mono ?_)
    (sampled_bound hm B.g B.h (W none) (fun i => W (some i)) hR hF (B.simple_bound hd))
  intro p hp ha
  apply hp
  apply direct_of_combine ha
  · intro s hs h
    simpa only [Test.vectors,h] using piece_mem (R := R) (v := B.v) hs h
  · intro s hs i h
    exact ⟨B.v s,piece_mem hs h,by simp only [Test.vectors,h]⟩

/-- One fixed direction and one fixed list of coefficients work for
a discrete path distribution. The number of pieces, the number of
rows and the assignment of visits to pieces may all vary with the path. -/
theorem choice {Ω : Type*} {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (ht : HasSum w 1) (B : Ω → Test R F κ)
    (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : ∀ ω, 2*(B ω).n ≤ d) {ε : ℝ}
    (he : (∑' ω, if ¬LinearIndependent R (B ω).m then w ω else 0) ≤ ε) :
    ∃ p : F × (κ → F), (∑' ω, if (B ω).fail p then w ω else 0) ≤
      ε + (2:ℝ)^((1:ℝ)-d/2) := by
  refine select_parameter hw ht (fun ω => ¬LinearIndependent R (B ω).m)
    (fun ω => (B ω).fail) (by positivity) ?_
    (fun ω h => (B ω).failure (not_not.mp h) hR hF (hd ω))

  apply le_trans _ he
  apply le_of_eq
  apply tsum_congr
  intro ω
  by_cases h : LinearIndependent R (B ω).m <;> simp [h]

end RandomWalks.Shears
