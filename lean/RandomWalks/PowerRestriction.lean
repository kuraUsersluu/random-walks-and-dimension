import RandomWalks.PowerDecay

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-- Consequences of the ambient operator hypotheses expressed on finite
sets. H i is the full i-step matrix. The step inequality is the effect of
restricting the intermediate vertex to a finite set, not a compression
of the entire path. The row lower bound is witnessed by a finite family
of transitions of weight at least s. -/
structure PowerKernel (U : Type*) (a : Seq) (s b B : ℝ) where
  H : ℕ → U → U → ℝ
  zero : ∀ x, H 0 x x = 1
  nonneg : ∀ i x y, 0 ≤ H i x y
  symm : ∀ i x y, H i x y = H i y x
  diag : ∀ i x, H i x x = a i
  step : ∀ i x y (T : Finset U), (∑ z ∈ T, H 1 x z * H i z y) ≤ H (i+1) x y
  psd : ∀ i (T : Finset U) (g : U → ℝ),
    0 ≤ ∑ x ∈ T, g x * ∑ y ∈ T, H i x y * g y
  contraction : ∀ i (T : Finset U) (g : U → ℝ),
    (∑ x ∈ T, g x * ∑ y ∈ T, H i x y * g y) ≤ ∑ x ∈ T, g x ^ 2
  rows : ∀ x (T : Finset U), ∑ y ∈ T, H 1 x y ≤ B
  heavy : ∀ x, ∃ T : Finset U, (∀ y ∈ T, s ≤ H 1 x y) ∧
    Real.exp (2*b) ≤ ∑ y ∈ T, H 1 x y

namespace PowerKernel
variable {U V : Type*} {a : Seq} {s b B : ℝ} (R : PowerKernel U a s b B)
include R

theorem entry (i : ℕ) (x y : U) : R.H i x y ≤ a i := by
  classical
  by_cases he : x = y
  · subst x
    exact (R.diag i y).le
  have hp := R.psd i {x,y} (fun z => if z = x then 1 else -1)
  simp only [sum_insert (show x ∉ ({y} : Finset U) by simp [he]), sum_singleton,
    if_true, if_neg (Ne.symm he), R.diag] at hp
  linarith only [hp, R.symm i x y]

lemma a_nonneg (o : U) (n : ℕ) : 0 ≤ a n :=
  (R.nonneg n o o).trans_eq (R.diag n o)

lemma a_le_one (o : U) (n : ℕ) : a n ≤ 1 := by
  have h := R.contraction n {o} (fun _ => 1)
  simpa only [sum_singleton, one_mul, mul_one, one_pow, R.diag] using h

variable [Fintype V] (c : Compression V) (e : V ↪ U)
    (hc : ∀ x y, c.Q x y = R.H 1 (e x) (e y))

include hc

lemma two_step (x : V) :
    ∑ y ∈ univ.map e, R.H 1 (e x) y * R.H 1 y (e x) = steps c.Q 2 x x := by
  classical
  rw [sum_map, show 2 = 1+1 by rfl, steps]
  apply sum_congr rfl
  intro y _
  simp [steps, hc]

theorem retained_row (hs : 0 < s) (x : V)
    (hx : a 2 - steps c.Q 2 x x < s^2) :
    Real.exp (2*b) ≤ ∑ y with s ≤ c.Q x y, c.Q x y := by
  classical
  obtain ⟨T,hT,hb⟩ := R.heavy (e x)
  have hin : ∀ y ∈ T, y ∈ univ.map e := by
    intro y hy
    by_contra h
    have ht := R.step 1 (e x) (e x) (insert y (univ.map e))
    rw [sum_insert h, R.two_step c e hc, R.diag, R.symm 1 y (e x)] at ht
    have hs' := mul_self_le_mul_self hs.le (hT y hy)
    norm_num at ht
    linarith only [hx, hs', ht]
  let S := univ.filter (fun y => s ≤ c.Q x y)
  have hsub : T ⊆ S.map e := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp (hin y hy)
    exact mem_map.mpr ⟨z, mem_filter.mpr ⟨hz, by rw [hc]; exact hT _ hy⟩, rfl⟩
  refine hb.trans ((sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => R.nonneg 1 (e x) y)).trans_eq ?_)
  rw [sum_map]
  exact sum_congr rfl (fun y _ => (hc x y).symm)

omit hc in
lemma quad (i : ℕ) :
    (∑ x, c.f x * ∑ y, R.H i (e x) (e y) * c.f y) ≤ 1 := by
  let g := Function.extend e c.f (fun _ => 0)
  have hg (x : V) : g (e x) = c.f x := e.injective.extend_apply _ _ _
  have h := R.contraction i (univ.map e) g
  simp only [sum_map, hg, c.norm] at h
  exact h

/-- All finite tests on a particular compression follow from the ambient
power kernel once its underlying matrix has been identified. -/
def ambient (hQ : ∀ x y, c.Q x y = R.H 1 (e x) (e y)) (hs : 0 < s) : c.Ambient a s b B where
  H i x y := R.H i (e x) (e y)
  zero x y := by
    rw [steps]
    split
    · rename_i h
      subst x
      exact (R.zero _).ge
    · exact R.nonneg _ _ _
  extend i x y := by
    have hr := R.step i (e x) (e y) (univ.map e)
    rw [sum_map] at hr
    simp_rw [hQ]
    exact hr
  diag i x := R.diag i (e x)
  bound i x y := R.entry i (e x) (e y)
  quad := R.quad c e
  rows x := by
    have hr := R.rows (e x) (univ.map e)
    rw [sum_map] at hr
    simp_rw [hQ]
    exact hr
  heavy := R.retained_row c e hQ hs

end PowerKernel
end RandomWalks
