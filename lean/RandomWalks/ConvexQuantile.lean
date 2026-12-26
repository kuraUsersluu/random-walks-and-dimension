import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

open Set Filter
open scoped Topology
noncomputable section

namespace RandomWalks.IntegerWalk

/-! The inverse of a convex survival function is convex.
Taking the least point of the sublevel set automatically gives zero
on the terminal interval corresponding to an atom at zero. -/

lemma strictAnti_survival {S : ℝ → ℝ} (hv : ConvexOn ℝ (Icc 0 1) S)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 < S t) (h1 : S 1 = 0) :
    StrictAntiOn S (Icc 0 1) := by
  intro x hx y hy hxy
  have hx1 := hxy.trans_le hy.2
  rcases hy.2.eq_or_lt with rfl|hy'
  · rw [h1]
    exact hp x ⟨hx.1,hx1⟩
  apply hv.lt_left_of_right_lt hx (right_mem_Icc.mpr zero_le_one)
  · rw [openSegment_eq_Ioo hx1]
    exact ⟨hxy,hy'⟩
  · rw [h1]
    exact hp y ⟨hy.1,hy'⟩

theorem convex_quantile {S : ℝ → ℝ} (hc : Continuous S)
    (hv : ConvexOn ℝ (Icc 0 1) S) (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 < S t)
    (h1 : S 1 = 0) :
    ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc 0 1) ∧ AntitoneOn Q (Icc 0 1) ∧
      ConvexOn ℝ (Icc 0 1) Q ∧ MapsTo Q (Icc 0 1) (Icc 0 1) ∧ Q 0 = 1 ∧
      ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, t < Q u ↔ u < S t := by
  let Q (u : ℝ) := sInf (Icc (0:ℝ) 1 ∩ S ⁻¹' Iic u)
  have hs := strictAnti_survival hv hp h1
  have hl (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      IsLeast (Icc (0:ℝ) 1 ∩ S ⁻¹' Iic u) (Q u) := by
    have hne : (Icc (0:ℝ) 1 ∩ S ⁻¹' Iic u).Nonempty :=
      ⟨1,⟨zero_le_one,le_rfl⟩,show S 1 ≤ u by rw [h1]; exact hu.1⟩
    obtain ⟨x,hx⟩ := (isCompact_Icc.inter_right (isClosed_Iic.preimage hc)).exists_isLeast hne
    unfold Q
    rw [hx.csInf_eq]
    exact hx
  have hm : MapsTo Q (Icc 0 1) (Icc 0 1) := fun u hu => (hl u hu).1.1
  have hq (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : S (Q u) ≤ u := (hl u hu).1.2
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      t < Q u ↔ u < S t := by
    refine ⟨fun h => lt_of_not_ge (fun hh => ?_),fun h => lt_of_not_ge (fun hh => ?_)⟩
    · exact h.not_ge ((hl u hu).2 ⟨ht,hh⟩)
    · exact h.not_ge ((hs.antitoneOn (hm hu) ht hh).trans (hq u hu))
  refine ⟨Q,?_,?_,⟨convex_Icc _ _,?_⟩,hm,?_,he⟩
  · intro u hu
    apply tendsto_order.mpr
    constructor
    · intro a ha
      by_cases h : a < 0
      · filter_upwards [self_mem_nhdsWithin] with v hv'
        exact h.trans_le (hm hv').1
      have ha' : a ∈ Icc (0:ℝ) 1 := ⟨not_lt.mp h,(ha.trans_le (hm hu).2).le⟩
      have he' := eventually_lt_nhds ((he u hu a ha').mp ha)
      filter_upwards [self_mem_nhdsWithin,he'.filter_mono nhdsWithin_le_nhds] with v hv' h'
      exact (he v hv' a ha').mpr h'
    · intro b hb
      by_cases h : 1 < b
      · filter_upwards [self_mem_nhdsWithin] with v hv'
        exact lt_of_le_of_lt (hm hv').2 h
      obtain ⟨c,hc',hcb⟩ := exists_between hb
      have hc'' : c ∈ Icc (0:ℝ) 1 := ⟨(hm hu).1.trans hc'.le,hcb.le.trans (not_lt.mp h)⟩
      have he' := eventually_gt_nhds ((hs (hm hu) hc'' hc').trans_le (hq u hu))
      filter_upwards [self_mem_nhdsWithin,he'.filter_mono nhdsWithin_le_nhds] with v hv' h'
      exact lt_of_le_of_lt ((hl v hv').2 ⟨hc'',h'.le⟩) hcb
  · intro u hu v hv' huv
    exact (hl v hv').2 ⟨hm hu,(hq u hu).trans huv⟩
  · intro u hu v hv' a b ha hb hab
    refine (hl _ (hv.1 hu hv' ha hb hab)).2 ⟨hv.1 (hm hu) (hm hv') ha hb hab,?_⟩
    exact (hv.2 (hm hu) (hm hv') ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hq u hu) ha)
        (mul_le_mul_of_nonneg_left (hq v hv') hb))
  · have h := hm (left_mem_Icc.mpr zero_le_one)
    refine h.2.eq_or_lt.resolve_right fun h' => ?_
    exact (hp _ ⟨h.1,h'⟩).not_ge (hq _ (left_mem_Icc.mpr zero_le_one))

end RandomWalks.IntegerWalk
