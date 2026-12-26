import RandomWalks.LawTensor

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Entropy and collision probability after forgetting a finite coordinate. -/
variable {G H : Type*} (ν : Law (G × H))

def first : Law G := ν.image Prod.fst

lemma first_avg (f : G → ℝ) : ν.first.avg f = ν.avg (fun p => f p.1) := ν.image_avg _ _

lemma first_mem {p : G × H} (hp : p ∈ ν.supp) : p.1 ∈ ν.first.supp :=
  mem_image.mpr ⟨p,hp,rfl⟩

lemma first_walk [Group G] [Group H] (n : ℕ) :
    ν.first.walk n = (ν.walk n).first := ν.image_walk (MonoidHom.fst G H) n

lemma first_entropy_le : ν.first.entropy ≤ ν.entropy := ν.entropy_image _

variable [Fintype H]

lemma first_prod {f : G × H → ℝ} (h : ∀ p, p ∉ ν.supp → f p = 0) :
    (∑ p ∈ ν.supp, f p) = ∑ g ∈ ν.first.supp, ∑ y : H, f (g,y) := by
  have hs : ν.supp ⊆ ν.first.supp ×ˢ (univ : Finset H) :=
    fun p hp => mem_product.mpr ⟨ν.first_mem hp,mem_univ _⟩
  rw [sum_subset hs (fun p _ hp => h p hp), sum_product]

lemma first_mass (x : G) : ν.first.w x = ∑ y : H, ν.w (x,y) := by
  rw [first,image_apply]
  rw [ν.first_prod (f := fun p => if p.1 = x then ν.w p else 0)
    (fun p hp => by simp [ν.off p hp])]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change (∑ g ∈ ν.first.supp, if g = x then ν.w (g,y) else 0) = ν.w (x,y)
  rw [sum_ite_eq']
  split
  · rfl
  · next hx => exact (ν.off _ fun hp => hx (ν.first_mem hp)).symm

lemma first_collision :
    ν.first.collision ≤ Fintype.card H * ν.collision := by
  have h : (∑ p ∈ ν.supp, ν.w p * ν.w p) =
     ∑ g ∈ ν.first.supp, ∑ y : H, ν.w (g,y) * ν.w (g,y) :=
    ν.first_prod (fun p hp => by simp [ν.off p hp])
  unfold collision avg
  rw [h,mul_sum]
  refine sum_le_sum fun g _ => ?_
  simp only [←sq, first_mass]
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset H)
    (fun _ => (1:ℝ)) (fun y => ν.w (g,y))

lemma entropy_le_first [Nonempty H] :
    ν.entropy ≤ ν.first.entropy + log (Fintype.card H) := by
  have hc : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  let q (p : G × H) := ν.first.w p.1 / Fintype.card H
  have hp (p) (h : p ∈ ν.supp) : 0 < q p :=
    div_pos (ν.first.pos _ (ν.first_mem h)) hc
  have hq : ∑ p ∈ ν.supp, q p ≤ 1 := by
    have hs : ν.supp ⊆ ν.first.supp ×ˢ (univ : Finset H) :=
      fun p h => mem_product.mpr ⟨ν.first_mem h,mem_univ _⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg (f := q) hs
      (fun p _ _ => div_nonneg (ν.first.nonneg _) hc.le)) ?_
    rw [sum_product,←ν.first.total]
    apply sum_le_sum
    intro x _
    simp [q,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne']
  refine (ν.cross_entropy hp hq).trans_eq ?_
  rw [entropy, first_avg, ←ν.avg_const (log (Fintype.card H)),←avg_add]
  refine ν.avg_congr fun p h => ?_
  unfold q
  rw [log_div (ν.first.pos _ (ν.first_mem h)).ne' hc.ne',info]
  ring

omit [Fintype H] in
lemma first_drift_le [Group G] [Group H] (d : WordLength G) (e : WordLength H) (n : ℕ) :
    ν.first.drift d n ≤ ν.drift (d.pair e) n := by
  unfold drift
  rw [first_walk,first_avg]
  apply avg_mono
  intro x _
  change (d.len x.1:ℝ) ≤ (↑(d.len x.1 + e.len x.2) : ℝ)
  exact_mod_cast Nat.le_add_right _ _

lemma drift_le_first [Group G] [Group H] (d : WordLength G) (n : ℕ) :
    ν.drift (d.pair (WordLength.bounded H)) n ≤ ν.first.drift d n + 1 := by
  unfold drift
  rw [first_walk,first_avg,←(ν.walk n).avg_const 1,←avg_add]
  apply avg_mono
  intro x _
  change (↑(d.len x.1 + (WordLength.bounded H).len x.2) : ℝ) ≤ (d.len x.1:ℝ)+1
  exact_mod_cast Nat.add_le_add_left (WordLength.bounded_le x.2) _

variable [Group G] [Group H]

lemma first_even_bounds (h : ν.Symmetric) (k : ν.first.Symmetric) (n : ℕ) :
    ν.first.evenCost n ≤ ν.evenCost n ∧
    ν.evenCost n ≤ ν.first.evenCost n + log (Fintype.card H) := by
  have hc : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hlo : (ν.walk (2*n)).w 1 ≤ (ν.first.walk (2*n)).w 1 := by
    rw [h.return_eq, k.return_eq,first_walk]
    exact collision_image _ _
  have hhi : (ν.first.walk (2*n)).w 1 ≤ Fintype.card H * (ν.walk (2*n)).w 1 := by
    rw [h.return_eq,k.return_eq,first_walk]
    exact first_collision _
  refine ⟨neg_le_neg (log_le_log (h.return_pos n) hlo),?_⟩
  have a := log_le_log (k.return_pos n) hhi
  rw [log_mul hc.ne' (h.return_pos n).ne'] at a
  unfold evenCost info
  linarith

end RandomWalks.Law
