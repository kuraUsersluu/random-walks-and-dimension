import RandomWalks.FieldEntropy

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {Ω : Type*} {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (ht : HasSum w 1)

include hw ht

lemma event_sum (p : Ω → Prop) : Summable (fun ω => if p ω then w ω else 0) := by
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) ht.summable
  · split <;> simp [hw]
  · split <;> simp [hw]

/-- A countable union bound for a random discrete environment. -/
lemma retained_probability (p : ℕ → Ω → Prop) {e : ℕ → ℝ} {C : ℝ}
    (he : HasSum e C)
    (hp : ∀ j, (∑' ω, if ¬p j ω then w ω else 0) ≤ e j) :
    1-C ≤ ∑' ω, if ∀ j, p j ω then w ω else 0 := by
  let f (j : ℕ) (ω : Ω) := if ¬p j ω then w ω else 0
  have hf (j : ℕ) (ω : Ω) : 0 ≤ f j ω := by unfold f; split <;> simp [hw]
  have e0 (j : ℕ) : 0 ≤ e j := (tsum_nonneg (hf j)).trans (hp j)
  let g (ω : Ω) := if ∀ j, p j ω then 0 else w ω
  have hs : Summable g := by
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) ht.summable
    · unfold g; split <;> simp [hw]
    · unfold g; split <;> simp [hw]
  have h : ∑' ω, g ω ≤ C := by
    apply hs.tsum_le_of_sum_le
    intro S
    have hex (ω : Ω) : ∃ j, g ω ≤ f j ω := by
      by_cases hx : ∀ j, p j ω
      · exact ⟨0,by simpa only [g,if_pos hx] using hf 0 ω⟩
      · obtain ⟨j,hj⟩ := not_forall.mp hx
        exact ⟨j,by simp [f,g,hx,hj]⟩
    choose i hi using hex
    calc
      _ ≤ ∑ ω ∈ S, ∑ j ∈ S.image i, f j ω := sum_le_sum fun ω hω =>
        (hi ω).trans (single_le_sum (f := fun j => f j ω)
          (fun j _ => hf j ω) (mem_image_of_mem i hω))
      _ ≤ ∑ j ∈ S.image i, e j := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => le_trans ?_ (hp j)
        have hf' : Summable (f j) := by
          refine Summable.of_nonneg_of_le (hf j) (fun ω => ?_) ht.summable
          unfold f; split <;> simp [hw]
        exact hf'.sum_le_tsum S (fun ω _ => hf j ω)
      _ ≤ C := (he.summable.sum_le_tsum _ (fun j _ => e0 j)).trans_eq he.tsum_eq
  have hh : (fun ω => if ∀ j, p j ω then w ω else 0) = fun ω => w ω - g ω := by
    funext ω
    unfold g
    split <;> simp
  rw [hh,ht.summable.tsum_sub hs,ht.tsum_eq]
  exact sub_le_sub_left h _

variable (R : Type*) [Field R] {T E ι : Type*} [AddCommGroup E] [Module R E]
  [Fintype ι] [Fintype T] (v : Ω → T → E) (c : Ω → ℕ → T → ι)

lemma rank_summable : Summable (fun ω => w ω * rank R (v ω)) := by
  refine Summable.of_nonneg_of_le (fun ω => mul_nonneg (hw ω) (by positivity))
    (fun ω => ?_) (ht.summable.mul_right (Fintype.card T:ℝ))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_le R (v ω)) (hw ω)

/-- Bad-block estimates at each time give the expected rank bound
on a finite observation window. No independence of the losses is assumed. -/
theorem expected_rank {e : ℕ → ℝ} {C : ℝ} (he : HasSum e C)
    (hn : ∀ ω, Nested (c ω)) (h₀ : ∀ ω, Function.Injective (c ω 0))
    (h₁ : ∀ ω, ∃ J, ∀ s t, c ω J s = c ω J t) (hv : ∀ ω t, v ω t ≠ 0)
    (hp : ∀ t j, (∑' ω, if ¬Direct R (v ω) (c ω j)
      {s | c ω (j+1) s = c ω (j+1) t} then w ω else 0) ≤ e j) :
    (Fintype.card T:ℝ)*(1-C) ≤ ∑' ω, w ω * rank R (v ω) := by
  let P (t : T) (j : ℕ) (ω : Ω) := Direct R (v ω) (c ω j)
    {s | c ω (j+1) s = c ω (j+1) t}
  let f (t : T) (ω : Ω) := if Kept R (v ω) (c ω) t then w ω else 0
  have hs (t : T) : Summable (f t) := event_sum hw ht _
  have h (t : T) : 1-C ≤ ∑' ω, f t ω := retained_probability hw ht (P t) he (hp t)
  have hu (ω : Ω) : ∑ t, f t ω ≤ w ω * rank R (v ω) := by
    have ha := rank_kept (R := R) (hn ω) (h₀ ω) (h₁ ω) (hv ω)
    have he : ∑ t, f t ω = w ω * (Fintype.card {t : T // Kept R (v ω) (c ω) t}:ℝ) := by
      simp only [f,Fintype.card_subtype,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rw [he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (hw ω)
  calc
    _ = ∑ _t : T, (1-C) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ t, ∑' ω, f t ω := sum_le_sum fun t _ => h t
    _ ≤ _ := by
      rw [←Summable.tsum_finsetSum (fun t _ => hs t)]
      exact (hasSum_sum (s := univ) (fun t _ => (hs t).hasSum)).summable.tsum_le_tsum hu
        (rank_summable hw ht R v)

end RandomWalks.Fields
