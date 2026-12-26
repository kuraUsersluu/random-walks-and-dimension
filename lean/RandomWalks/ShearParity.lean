import RandomWalks.ShearSamples

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

variable {R ι κ : Type*} [Field R] [Fintype ι]

lemma row_relation {m : ι → κ → R} (h : ¬LinearIndependent R m) :
    ∃ u : ι → R, (∃ i, u i ≠ 0) ∧ ∑ i, u i • m i = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨u,hu,i,hi⟩ := h
  exact ⟨u,⟨i,hi⟩,hu⟩

lemma determine_row {m m' : ι → κ → R} {u : ι → R} {i : ι}
    (hm : ∑ j, u j • m j = 0) (hm' : ∑ j, u j • m' j = 0) (hi : u i ≠ 0)
    (he : ∀ j, j ≠ i → m j = m' j) : m = m' := by
  have ht : ∑ j ∈ univ.erase i, u j • m j = ∑ j ∈ univ.erase i, u j • m' j :=
    sum_congr rfl fun j hj => by rw [he _ (mem_erase.mp hj).1]
  have hs := hm.trans hm'.symm
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ _ (mem_univ i),ht] at hs
  have hv : m i = m' i := by
    funext k
    exact mul_left_cancel₀ hi (congrFun (add_left_cancel hs) k)
  exact funext fun j => if h : j = i then by rw [h,hv] else he j h


variable [Fintype κ] [Finite R]

lemma count_rows :
    Nat.card {m : ι → κ → R // ¬LinearIndependent R m} * Nat.card (κ → R) ≤
      Nat.card (ι → κ → R) * Nat.card (ι → R) := by
  let B := {m : ι → κ → R // ¬LinearIndependent R m}
  choose v hv hz using fun m : B => row_relation m.property
  let index (u : ι → R) (h : ∃ i, u i ≠ 0) := h.choose
  let pick (m : B) := index (v m) (hv m)
  let code (p : B × (κ → R)) :=
    (Function.update p.1.val (pick p.1) p.2,v p.1)
  have hinj : Function.Injective code := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain ⟨hc,he⟩ := Prod.mk.inj h
    change v a = v b at he
    have hi : pick a = pick b := by
      unfold pick index
      congr 1
      rw [he]
    change Function.update a.val (pick a) x = Function.update b.val (pick b) y at hc
    rw [←hi] at hc
    have hxy : x = y := by simpa using congrFun hc (pick a)
    have h₁ := hz b
    rw [←he] at h₁
    have h₂ : v a (pick a) ≠ 0 := (hv a).choose_spec
    have hab : a.val = b.val := determine_row (hz a) h₁ h₂ fun j hj => by
      simpa only [Function.update_of_ne hj] using congrFun hc j
    exact Prod.ext (Subtype.ext hab) hxy
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective code hinj

/-- Independent fair bits give a rectangular matrix of full row rank
except with probability at most 2^(number of rows - number of columns). -/
theorem rows_probability (hR : Nat.card R = 2) :
    Fields.chance (fun m : ι → κ → R => ¬LinearIndependent R m) ≤
      (2:ℝ)^(Nat.card ι) / (2:ℝ)^(Nat.card κ) := by
  have h := count_rows (R := R) (ι := ι) (κ := κ)
  rw [Nat.card_fun (α := κ) (β := R),Nat.card_fun (α := ι) (β := R),hR,
    mul_comm (Nat.card (ι → κ → R))] at h
  have hp : (0:ℝ) < Nat.card (ι → κ → R) := by exact_mod_cast Nat.card_pos
  rw [Fields.chance,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast h

end RandomWalks.Shears
