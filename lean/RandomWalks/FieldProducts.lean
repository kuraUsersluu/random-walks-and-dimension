import RandomWalks.FieldRandom

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {F : Type*} [Field F]

/-- Relative multipliers at the initial positions of the successive
pieces. Each separating edge may be read in either direction. -/
def prefixes (b : ι → Fˣ) (rev : ι → Bool) (a : ι → Fˣ) (i : ι) :=
  ∏ j with j ≤ i, b j * (if rev j then (a j)⁻¹ else a j)

lemma prefixes_injective (b : ι → Fˣ) (rev : ι → Bool) :
    Function.Injective (prefixes b rev) := by
  intro x y h
  by_contra hxy
  let S := univ.filter (fun j => x j ≠ y j)
  have hs : S.Nonempty := by
    by_contra h
    apply hxy
    exact funext fun i => by
      by_contra he
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  let i := S.min' hs
  have hi : x i ≠ y i := (mem_filter.mp (S.min'_mem hs)).2
  let T := univ.filter (fun j => j ≤ i)
  have ht : i ∈ T := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have he : ∀ j ∈ T.erase i, x j = y j := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    by_contra hdiff
    exact hne (le_antisymm (mem_filter.mp hj).2
      (S.min'_le j (mem_filter.mpr ⟨mem_univ _,hdiff⟩)))
  have hp := congrFun h i
  unfold prefixes at hp
  rw [←prod_erase_mul _ _ ht,←prod_erase_mul _ _ ht] at hp
  have hz : ∏ j ∈ T.erase i, b j * (if rev j then (x j)⁻¹ else x j) =
      ∏ j ∈ T.erase i, b j * (if rev j then (y j)⁻¹ else y j) :=
    prod_congr rfl fun j hj => by rw [he j hj]
  rw [hz] at hp
  have hr := mul_left_cancel (mul_left_cancel hp)
  split at hr
  · exact hi (inv_injective hr)
  · exact hi hr

variable {R : Type*} [Field R] [Algebra R F] [Finite F]
  (V : Submodule R F) (U : ι → Submodule R F)

/-- Products of the fresh random variables may come from a
surjective homomorphism. This includes a sample of a random list
at distinct positions. -/
theorem products_bound {A : Type*} [Group A] [Finite A] (φ : A →* (ι → Fˣ))
    (hφ : Function.Surjective φ) (b : ι → Fˣ) (rev : ι → Bool)
    (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : 2 * (finrank R V + ∑ i, finrank R (U i)) ≤ d) :
    chance (fun a => ¬Function.Injective (combine V U (prefixes b rev (φ a)))) ≤
      (2:ℝ)^((1:ℝ)-d/2) := by
  apply le_trans (onto φ hφ (fun x => ¬Function.Injective (combine V U (prefixes b rev x))))
  apply le_trans (permute (prefixes b rev) (prefixes_injective b rev)
    (fun x => ¬Function.Injective (combine V U x)))
  exact direct_sum V U hR hF hd

theorem list_bound {κ : Type*} [Finite κ] {i : ι → κ}
    (hi : Function.Injective i) (b : ι → Fˣ) (rev : ι → Bool)
    (hR : Nat.card R = 2) {d : ℕ} (hF : Nat.card F = 2^d)
    (hd : 2 * (finrank R V + ∑ i, finrank R (U i)) ≤ d) :
    chance (fun a : κ → Fˣ => ¬Function.Injective (combine V U (prefixes b rev (a ∘ i)))) ≤
      (2:ℝ)^((1:ℝ)-d/2) :=
  products_bound V U (select F i) (select_onto F hi) b rev hR hF hd

end RandomWalks.Fields
