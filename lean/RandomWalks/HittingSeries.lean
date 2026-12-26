import RandomWalks.Hitting

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Hitting

variable {V : Type*} {P : V → Row V} {o : V} {H : V → ℝ} {l : Seq}

/-- Harmonic levels at successive finite cuts. The root is held
at zero. Each level increment is positive. -/
structure Levels (P : V → Row V) (o : V) (H : V → ℝ) (l : Seq) : Prop where
  pos : ∀ n, 0 < l n
  root : H o = 0
  harm : ∀ x, x ≠ o → (P x).eval H = H x
  down : ∀ x, x ≠ o → ∃ y, H y < H x ∧ (P x).uses y
  finite : ∀ n, ∃ S : Finset V, ∀ x, H x < cumul l n → x ∈ S
  cover : ∀ x, ∃ n, H x ≤ cumul l n

namespace Levels
variable (h : Levels P o H l)
include h

theorem cut_bound (n : ℕ) : 1 - (P o).eval H / cumul l n ≤ returnProb P o :=
  barrier P o h.root h.harm h.down
    (sum_pos (fun i _ => h.pos i) (nonempty_range_iff.mpr (by omega))) (h.finite n)

theorem finite_value (hs : Summable l) :
    returnProb P o = 1 - (P o).eval H / (∑' i, l i) := by
  have hp : 0 < ∑' i, l i := (h.pos 0).trans_le
    (hs.le_tsum 0 fun i _ => (h.pos i).le)
  refine le_antisymm (barrier_upper P o h.root h.harm hp ?_) ?_
  · intro x
    obtain ⟨n,hn⟩ := h.cover x
    exact hn.trans (cumul_le (fun i => (h.pos i).le) hs.hasSum _)
  · exact le_of_tendsto (tendsto_const_nhds.sub
      (tendsto_const_nhds.div (cumul_limit hs.hasSum) hp.ne'))
      (Eventually.of_forall h.cut_bound)

theorem infinite_value (hs : ¬ Summable l) : returnProb P o = 1 := by
  have ht : Tendsto (cumul l) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (h.pos i).le)).mp hs).comp
      (tendsto_add_atTop_nat 1)
  have u := le_of_tendsto (tendsto_const_nhds.sub
    ((tendsto_const_nhds (x := (P o).eval H)).div_atTop ht)) (Eventually.of_forall h.cut_bound)
  exact le_antisymm (return_le P o) (by simpa using u)

theorem recurrent (hp : 0 < (P o).eval H) :
    returnProb P o = 1 ↔ ¬ Summable l := by
  refine ⟨fun he hs => ?_,h.infinite_value⟩
  have ht : 0 < ∑' i, l i := (h.pos 0).trans_le (hs.le_tsum 0 fun i _ => (h.pos i).le)
  exact (sub_lt_self 1 (div_pos hp ht)).ne ((h.finite_value hs).symm.trans he)

end Levels
end Hitting
end RandomWalks
