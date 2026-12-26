import RandomWalks.LiftWeights
import RandomWalks.PowerAt

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! The three exponents of a finite-support group walk. -/
variable {G H : Type*} [Group G] [Group H]

structure Exponents (μ : Law G) (d : WordLength G) (α β γ : ℝ) : Prop where
  distance : PowerAt (μ.drift d) α
  entropy : PowerAt (fun n => (μ.walk n).entropy) β
  cost : PowerAt μ.evenCost γ

namespace Exponents
variable {μ : Law G} {ν : Law H} {d : WordLength G} {e : WordLength H}
  {α β γ a b c : ℝ}

lemma change_metric (u : μ.Exponents d α β γ) (d' : WordLength G) :
    μ.Exponents d' α β γ := by
  obtain ⟨C,hc,h⟩ := μ.drift_compare d d'
  obtain ⟨D,hd,k⟩ := μ.drift_compare d' d
  refine ⟨u.distance.transfer (B := 0) (A := 0) hc hd ?_ ?_,u.entropy,u.cost⟩
  · simpa only [add_zero] using Eventually.of_forall (f := atTop) h
  · simpa only [add_zero] using Eventually.of_forall (f := atTop) k

lemma pair (u : μ.Exponents d α β γ) (v : ν.Exponents e a b c)
    (hμ : μ.Symmetric) (hν : ν.Symmetric) :
    (μ.tensor ν).Exponents (d.pair e) (max α a) (max β b) (max γ c) where
  distance := by
    convert u.distance.add v.distance using 1
    exact funext (tensor_drift μ ν d e)
  entropy := by
    convert u.entropy.add v.entropy using 1
    exact funext (tensor_entropy_walk μ ν)
  cost := by
    convert u.cost.add v.cost using 1
    exact funext (tensor_even μ ν hμ hν)

lemma lazy_walk (u : μ.Exponents d α β γ) (h : μ.Symmetric) :
    μ.lazyStep.Exponents d α β γ where
  distance := by
    refine ⟨u.distance.positive,?_,?_⟩
    · intro p hp ha
      refine u.distance.lower_transfer (C := 2) (B := 0) (by norm_num) ?_ hp ha
      exact Eventually.of_forall fun n => by simpa using μ.lazy_drift_lower d n
    · intro p hp
      filter_upwards [u.distance.ceiling hp] with n hn
      rw [lazy_drift]
      exact avg_le _ fun j hj => hn j (clock_bound hj)
  entropy := by
    refine ⟨u.entropy.positive,?_,?_⟩
    · intro p hp hb
      refine u.entropy.lower_transfer (C := 2) (B := 0) (by norm_num) ?_ hp hb
      exact Eventually.of_forall fun n => by simpa using μ.lazy_entropy_lower n
    · intro p hp
      obtain ⟨q,hq,hp'⟩ := exists_between hp
      filter_upwards [u.entropy.upper q hq,growth.log_add_one (u.entropy.positive.trans hq),
        growth.absorb hp' 2] with n h1 h2 h3
      linarith [μ.lazy_entropy_upper n]
  cost := by
    let C := μ.evenCost 1
    have hc : 0 ≤ C := h.evenCost_nonneg _
    apply u.cost.transfer (C := 4+C) (B := (4+C)*C) (D := 1) (A := log 2)
      (by positivity) (by norm_num)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [mul_add,C] using h.lazy_cost_lower hn
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simpa only [one_mul] using h.lazy_cost_upper hn

lemma extension [Fintype H] {ρ : Law (G × H)} (u : ρ.first.Exponents d α β γ)
    (h : ρ.Symmetric) (k : ρ.first.Symmetric) :
    ρ.Exponents (d.pair (WordLength.bounded H)) α β γ where
  distance := by
    apply u.distance.transfer (C := 1) (B := 0) (D := 1) (A := 1) (by norm_num) (by norm_num)
    · exact Eventually.of_forall fun n => by
        simpa using ρ.first_drift_le d (WordLength.bounded H) n
    · exact Eventually.of_forall fun n => by simpa using ρ.drift_le_first d n
  entropy := by
    apply u.entropy.transfer (C := 1) (B := 0) (D := 1) (A := log (Fintype.card H))
      (by norm_num) (by norm_num)
    · exact Eventually.of_forall fun n => by
        simpa only [first_walk,one_mul,add_zero] using (ρ.walk n).first_entropy_le
    · exact Eventually.of_forall fun n => by
        simpa only [first_walk,one_mul] using (ρ.walk n).entropy_le_first
  cost := by
    apply u.cost.transfer (C := 1) (B := 0) (D := 1) (A := log (Fintype.card H))
      (by norm_num) (by norm_num)
    · exact Eventually.of_forall fun n => by simpa using (ρ.first_even_bounds h k n).1
    · exact Eventually.of_forall fun n => by simpa using (ρ.first_even_bounds h k n).2

end Exponents

end RandomWalks.Law
