import RandomWalks.DimensionDyadic

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Renewal

variable {p f : Seq} (h : Renewal p f)
include h

lemma rectangle (n k : ℕ) :
    1 + cumul f n * cumul p k ≤ cumul p (n+k) := by
  rw [h.cumulative (n+k),cumul_conv]
  apply add_le_add le_rfl
  change (∑ i ∈ range (n+1), f i) * cumul p k ≤
    ∑ i ∈ range (n+k+1), f i * cumul p (n+k-i)
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : n+1 ≤ n+k+1))
    (fun i _ _ => mul_nonneg (h.f_nonneg i) (cumul_nonneg h.p_nonneg _)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (cumul_mono h.p_nonneg (by have := mem_range.mp hi; omega)) (h.f_nonneg _)

omit h in
lemma increment (hp : ∀ i, p i ≤ 1) (n k : ℕ) :
    cumul p (n+k) ≤ cumul p k + n := by
  rw [cumul,←sum_range_add_sum_Ico p (by omega : k+1 ≤ n+k+1)]
  apply add_le_add le_rfl
  have t := sum_le_sum (s := Ico (k+1) (n+k+1)) (fun i _ => hp i)
  simpa only [sum_const,Nat.card_Ico,Nat.add_sub_add_right,Nat.add_sub_cancel,nsmul_eq_mul,
    mul_one] using t

/-- A bounded renewal mass forces a genuine, possibly defective,
first-return law. No probability-space construction is needed. -/
theorem first_le_one (hp : ∀ i, p i ≤ 1) (n : ℕ) : cumul f n ≤ 1 := by
  by_contra! he
  have ht (k : ℕ) : cumul p k ≤ n/(cumul f n-1) := by
    rw [le_div_iff₀ (sub_pos.mpr he)]
    linarith only [h.rectangle n k,increment hp n k]
  have hs := ReturnTail.summable h.p_nonneg
    (div_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr he.le)) ht
  have lim := cumul_limit hs.hasSum
  have t := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (lim.const_mul (cumul f n)))
    (lim.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id))
    (Eventually.of_forall (h.rectangle n))
  linarith only [t,mul_le_mul_of_nonneg_right he.le (show 0 ≤ ∑' i, p i from tsum_nonneg h.p_nonneg)]

theorem first_total (hp : ∀ i, p i ≤ 1) :
    Summable f ∧ (∑' i, f i) ≤ 1 := by
  have hs := ReturnTail.summable h.f_nonneg zero_le_one (h.first_le_one hp)
  exact ⟨hs,le_of_tendsto (cumul_limit hs.hasSum)
    (Eventually.of_forall (h.first_le_one hp))⟩

theorem return_iff (hp : ∀ i, p i ≤ 1) :
    (∑' i, f i) = 1 ↔ ¬ Summable p := by
  obtain ⟨hf,hl⟩ := h.first_total hp
  constructor
  · intro he hs
    have h0 := h.green_identity hf.hasSum hs.hasSum
    rw [he,sub_self,mul_zero] at h0
    exact zero_ne_one h0
  · intro hn
    exact hl.eq_or_lt.resolve_right (fun ht => hn (h.summable_of_escape hf.hasSum ht))

theorem return_value (hp : ∀ i, p i ≤ 1) (hs : Summable p) :
    (∑' i, f i) = 1 - 1/(∑' i, p i) := by
  have hx : 0 < ∑' i, p i := zero_lt_one.trans_le
    ((h.green_ge_one 0).trans (cumul_le h.p_nonneg hs.hasSum _))
  have ht : 1-(∑' i, f i) = 1/(∑' i, p i) := by
    rw [eq_div_iff hx.ne',mul_comm]
    exact h.green_identity (h.first_total hp).1.hasSum hs.hasSum
  linarith only [ht]

end Renewal

namespace Dimension
variable {p f : Seq}

def evenPart (p : Seq) (n : ℕ) := p (2*n)

theorem summable_even (hp : ∀ i, 0 ≤ p i) (ho : ∀ i, p (2*i+1) ≤ p (2*i)) :
    Summable p ↔ Summable (evenPart p) := by
  constructor
  · exact fun hs => hs.comp_injective (show Function.Injective (fun i : ℕ => 2*i) from
      fun i j e => by dsimp at e; omega)
  · intro hs
    exact hs.even_add_odd (Summable.of_nonneg_of_le (fun i => hp _) ho hs)

theorem return_dyadic (h : Renewal p f) (hp : ∀ i, p i ≤ 1)
    (ho : ∀ i, p (2*i+1) ≤ p (2*i)) (hm : Antitone (evenPart p)) :
    (∑' i, f i) = 1 ↔ ¬ Summable (dyadic (evenPart p)) := by
  rw [h.return_iff hp,summable_even h.p_nonneg ho,
    condensation (u := evenPart p) (fun i => h.p_nonneg (2*i)) (fun _ _ _ hi => hm hi)]

end Dimension

end RandomWalks
