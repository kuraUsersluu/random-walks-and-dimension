import RandomWalks.FieldLoss

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable {Ω A : Type*} (w : Ω → ℝ) (K : Ω → Law A)

def mix (a : A) := ∑' ω, w ω * (K ω).w a

variable {w} (hw : ∀ ω, 0 ≤ w ω) (ht : HasSum w 1)
include hw ht

lemma mix_col (a : A) : Summable (fun ω => w ω * (K ω).w a) :=
  Summable.of_nonneg_of_le (fun ω => mul_nonneg (hw ω) ((K ω).nonneg _))
    (fun ω => mul_le_of_le_one_right (hw ω) ((K ω).le_one _)) ht.summable

lemma mix_sum (S : Finset A) : ∑ a ∈ S, mix w K a ≤ 1 := by
  unfold mix
  rw [←Summable.tsum_finsetSum (fun a _ => mix_col K hw ht a)]
  refine le_trans ((hasSum_sum (s := S) (fun a _ => (mix_col K hw ht a).hasSum)).summable.tsum_le_tsum
    ?_ ht.summable) ht.tsum_eq.le
  intro ω
  rw [←mul_sum]
  exact mul_le_of_le_one_right (hw ω) ((K ω).weigh S)

lemma mix_pos {ω : Ω} (hp : 0 < w ω) {a : A} (ha : a ∈ (K ω).supp) :
    0 < mix w K a := by
  have h := (mix_col K hw ht a).sum_le_tsum {ω}
    (fun z _ => mul_nonneg (hw z) ((K z).nonneg a))
  rw [sum_singleton] at h
  exact (mul_pos hp ((K ω).pos a ha)).trans_le h

lemma mix_test {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) (S : Finset Ω) :
    ∑ ω ∈ S, w ω * (K ω).avg f ≤
      ∑ a ∈ S.biUnion (fun ω => (K ω).supp), mix w K a * f a := by
  let T := S.biUnion (fun ω => (K ω).supp)
  have he (ω : Ω) (hω : ω ∈ S) : (K ω).avg f = ∑ a ∈ T, (K ω).w a * f a := by
    refine sum_subset (fun a ha => mem_biUnion.mpr ⟨ω,hω,ha⟩) (fun a _ ha => ?_)
    rw [(K ω).off a ha,zero_mul]
  calc
    _ = ∑ ω ∈ S, ∑ a ∈ T, w ω * (K ω).w a * f a := by
      refine sum_congr rfl fun ω hω => ?_
      rw [he ω hω,mul_sum]
      simp only [mul_assoc]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((mix_col K hw ht a).sum_le_tsum S (fun z _ => mul_nonneg (hw z) ((K z).nonneg _))) (hf a)

lemma mix_normalized : HasSum (mix w K) 1 := by
  have hp (a : A) : 0 ≤ mix w K a := tsum_nonneg fun ω => mul_nonneg (hw ω) ((K ω).nonneg a)
  have hs := summable_of_sum_le hp (mix_sum K hw ht)
  refine hs.hasSum_iff.mpr (le_antisymm (hs.tsum_le_of_sum_le (mix_sum K hw ht)) ?_)
  rw [←ht.tsum_eq]
  apply ht.summable.tsum_le_of_sum_le
  intro S
  have h := mix_test K hw ht (f := fun _ => 1) (fun _ => zero_le_one) S
  simp only [Law.avg_const,mul_one] at h
  exact h.trans (hs.sum_le_tsum _ (fun a _ => hp a))

/-- Entropy of a countable mixture dominates the mean of the
conditional entropies. Existence of a finite entropy is explicit. -/
theorem mixture {H : ℝ}
    (hH : HasSum (fun a => mix w K a * (-log (mix w K a))) H) :
    Summable (fun ω => w ω * (K ω).entropy) ∧
    ∑' ω, w ω * (K ω).entropy ≤ H := by
  have hp (a : A) : 0 ≤ mix w K a := tsum_nonneg fun ω => mul_nonneg (hw ω) ((K ω).nonneg a)
  have hf (a : A) : 0 ≤ -log (mix w K a) := by
    refine neg_nonneg.mpr (log_nonpos (hp _) ?_)
    simpa using mix_sum K hw ht {a}
  have hu (S : Finset Ω) : ∑ ω ∈ S, w ω * (K ω).entropy ≤ H := by
    apply le_trans _ (le_trans (mix_test K hw ht hf S)
      ((hH.summable.sum_le_tsum _ (fun a _ => mul_nonneg (hp a) (hf a))).trans_eq hH.tsum_eq))
    refine sum_le_sum fun ω _ => ?_
    rcases (hw ω).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left
        ((K ω).cross_entropy (fun _ ha => mix_pos K hw ht h ha)
          (mix_sum K hw ht _)) h.le
  have hs := summable_of_sum_le
    (fun ω => mul_nonneg (hw ω) (K ω).entropy_nonneg) hu
  exact ⟨hs,hs.tsum_le_of_sum_le hu⟩

end RandomWalks.Fields
