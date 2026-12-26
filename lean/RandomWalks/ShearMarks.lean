import RandomWalks.ShearParity

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]


variable {R ι κ J : Type*} [Field R]

/-- Each independent switch coin belongs to one entry of the matrix.
The entries add the coins in their respective cells. -/
def parity (R : Type*) [Field R] [Fintype J] (cell : J → ι × κ) :
    (J → R) →+ (ι → κ → R) where
  toFun x i k := ∑ j with cell j = (i,k), x j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [sum_add_distrib]

variable [Fintype J] {cell : J → ι × κ}

lemma parity_onto (R : Type*) [Field R] (hc : Function.Surjective cell) :
    Function.Surjective (parity R cell) := by
  choose pick hp using hc
  intro m
  let coin (j : J) := if pick (cell j) = j then m (cell j).1 (cell j).2 else 0
  refine ⟨coin,?_⟩
  funext i k
  change (∑ j with cell j = (i,k), coin j) = m i k
  rw [sum_eq_single_of_mem (pick (i,k)) (mem_filter.mpr ⟨mem_univ _,hp _⟩)]
  · simp only [coin,hp,if_true]
  · intro j hj hne
    have hn : pick (cell j) ≠ j := by rw [(mem_filter.mp hj).2]; exact Ne.symm hne
    simp only [coin,if_neg hn]

/-- Once each entry has at least one mark, the failure probability
for the parity matrix is bounded uniformly in the numbers of marks. -/
theorem marked_rows [Fintype ι] [Fintype κ] [Finite R] (hR : Nat.card R = 2)
    (hc : Function.Surjective cell) :
    Fields.chance (fun x : J → R => ¬LinearIndependent R (parity R cell x)) ≤
      (2:ℝ)^(Nat.card ι) / (2:ℝ)^(Nat.card κ) :=
  (additive_onto (parity R cell) (parity_onto R hc) (fun m => ¬LinearIndependent R m)).trans
    (rows_probability hR)

end RandomWalks.Shears
