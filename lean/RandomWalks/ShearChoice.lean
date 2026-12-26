import RandomWalks.ShearDirect

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Shears
variable {F : Type*} [Field F]

open Fields

variable {A Ω : Type*} [Finite A] [Nonempty A]
  {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ht : HasSum w 1)

include hw ht

/-- Given a discrete distribution of paths, choose one parameter
with small path failure probability. The exceptional paths need
no conditional estimate. -/
theorem select_parameter (bad : Ω → Prop) (fail : Ω → A → Prop)
    {ε u : ℝ} (hu : 0 ≤ u)
    (hb : (∑' ω, if bad ω then w ω else 0) ≤ ε)
    (hf : ∀ ω, ¬bad ω → chance (fail ω) ≤ u) :
    ∃ a, (∑' ω, if fail ω a then w ω else 0) ≤ ε + u := by
  letI := Fintype.ofFinite A
  let k := (Fintype.card A:ℝ)
  have hk : 0 < k := by unfold k; positivity
  let p (a : A) (ω : Ω) := if fail ω a then w ω else 0
  let b (ω : Ω) := if bad ω then w ω else 0
  have hs (a : A) : Summable (p a) := event_sum hw ht (fun ω => fail ω a)
  have hb' : Summable b := event_sum hw ht bad
  have he (ω : Ω) : ∑ a, p a ω ≤ k * (b ω + w ω * u) := by
    by_cases h : bad ω
    · have h₀ : ∑ a, p a ω ≤ ∑ _a : A, w ω := by
        apply sum_le_sum
        intro a _
        unfold p
        split <;> simp [hw]
      rw [sum_const,nsmul_eq_mul,card_univ] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_left
        (by simpa [b,h] using add_le_add_right (mul_nonneg (hw ω) hu) (w ω)) hk.le)
    · have h₀ := hf ω h
      rw [chance,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,div_le_iff₀ hk] at h₀
      simp only [p,←sum_filter,sum_const,nsmul_eq_mul,b,if_neg h,zero_add]
      rw [Fintype.card_subtype] at h₀
      exact (mul_le_mul_of_nonneg_right h₀ (hw ω)).trans_eq (by ring)
  have hm : ∑ a, ∑' ω, p a ω ≤ k * (ε + u) := by
    rw [←Summable.tsum_finsetSum (fun a _ => hs a)]
    have hs' := (hasSum_sum (s := univ) (fun a _ => (hs a).hasSum)).summable
    refine (hs'.tsum_le_tsum he ((hb'.add (ht.summable.mul_right u)).mul_left k)).trans ?_
    rw [tsum_mul_left,hb'.tsum_add (ht.summable.mul_right u),tsum_mul_right,ht.tsum_eq,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hb _) hk.le
  by_contra! hn
  have hk' : ∑ _a : A, (ε + u) < ∑ a, ∑' ω, p a ω :=
    sum_lt_sum_of_nonempty univ_nonempty (fun a _ => hn a)
  rw [sum_const,nsmul_eq_mul,card_univ] at hk'
  exact hk'.not_ge hm

end RandomWalks.Shears
