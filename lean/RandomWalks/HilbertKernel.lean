import RandomWalks.HilbertPowers

open Finset Filter
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace HilbertKernel

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {Q : E →L[ℝ] E} {s b B : ℝ}

lemma heavy_witness {f : V → ℝ} {L : ℝ} (hf : Summable f) (hs : 0 < s)
    (hL : L ≤ ∑' y, if s ≤ f y then f y else 0) :
    ∃ T : Finset V, (∀ y ∈ T, s ≤ f y) ∧ L ≤ ∑ y ∈ T, f y := by
  classical
  have he : ∀ᶠ y in cofinite, f y < s := hf.tendsto_cofinite_zero.eventually_lt_const hs
  have ht : {y | s ≤ f y}.Finite := by
    simpa only [not_lt] using eventually_cofinite.mp he
  have hmem (y : V) : y ∈ ht.toFinset ↔ s ≤ f y := ht.mem_toFinset
  refine ⟨ht.toFinset, fun y hy => (hmem y).mp hy, hL.trans_eq ?_⟩
  calc
    _ = ∑ y ∈ ht.toFinset, if s ≤ f y then f y else 0 := by
        apply tsum_eq_sum
        intro y hy
        exact if_neg (mt (hmem y).mpr hy)
    _ = _ := sum_congr rfl fun y hy => if_pos ((hmem y).mp hy)

def tests (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hn : ∀ x y, 0 ≤ entry e Q x y) (o : V)
    (hd : ∀ i : ℕ, ∀ x, entry e (Q^i) x x = entry e (Q^i) o o)
    (hr : ∀ x, Summable (entry e Q x)) (hu : ∀ x, ∑' y, entry e Q x y ≤ B)
    (hs : 0 < s)
    (hl : ∀ x, Real.exp (2*b) ≤ ∑' y, if s ≤ entry e Q x y then entry e Q x y else 0) :
    PowerKernel V (fun i => entry e (Q^i) o o) s b B where
  H i := entry e (Q^i)
  zero x := by
    rw [entry, pow_zero, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq,
      he.norm_eq_one x, one_pow]
  nonneg := nonneg_pow he hbasis hn
  symm := fun i x y => symm_entry hQ i x y
  diag := hd
  step i x y T := by
    rw [pow_one, pow_succ']
    have h := compose hbasis Q (Q^i) x y
    exact (h.summable.sum_le_tsum T (fun z _ =>
      mul_nonneg (hn x z) (nonneg_pow he hbasis hn i z y))).trans_eq h.tsum_eq
  psd i T g := by rw [← finite_form]; exact positive_pow hQ hp i _
  contraction i T g := by rw [← finite_form, ← finite_norm he]; exact form_le h1 i _
  rows x T := by
    rw [pow_one]
    exact ((hr x).sum_le_tsum T (fun y _ => hn x y)).trans (hu x)
  heavy x := by
    rw [pow_one]
    exact heavy_witness (hr x) hs (hl x)

/-- Return estimate for a symmetric positive semidefinite norm-one
operator, stated directly with respect to an orthonormal basis. The
rows are summable and all powers have constant diagonal. -/
theorem decay (he : Orthonormal ℝ e)
    (hbasis : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hQ : Q.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,Q v⟫) (h1 : ‖Q‖ = 1)
    (hn : ∀ x y, 0 ≤ entry e Q x y) (o : V)
    (hd : ∀ i : ℕ, ∀ x, entry e (Q^i) x x = entry e (Q^i) o o)
    (hr : ∀ x, Summable (entry e Q x)) (hu : ∀ x, ∑' y, entry e Q x y ≤ B)
    (hs : 0 < s) (hb : 0 < b)
    (hl : ∀ x, Real.exp (2*b) ≤ ∑' y, if s ≤ entry e Q x y then entry e Q x y else 0) :
    Summable (fun i : ℕ => entry e (Q^i) o o) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
        (∑' i : ℕ, entry e (Q^(n+i)) o o) ≤ D / √n ∧
          entry e (Q^n) o o ≤ 4 * D / ((n : ℝ) * √n) := by
  let R := tests he hbasis hQ hp h1 hn o hd hr hu hs hl
  apply R.decay o _ (antitone hQ hp h1 (e o)) hs hb
  intro d hd'
  obtain ⟨T,u,ht,h⟩ := top_finite he hbasis hQ hp h1 d hd'
  refine ⟨T,u,ht,?_⟩
  change d ≤ ∑ x ∈ T, u x * ∑ y ∈ T, entry e (Q^1) x y * u y
  rw [pow_one]
  exact h

end HilbertKernel
end RandomWalks
