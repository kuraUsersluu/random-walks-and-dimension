import RandomWalks.FiniteTop

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks
namespace PowerKernel
open FiniteTop

variable {U : Type*} {a : Seq} {s b B : ℝ} (R : PowerKernel U a s b B)

/-- Norm one tested only on finitely supported unit vectors. -/
def TopOne : Prop :=
  ∀ d : ℝ, d < 1 → ∃ (T : Finset U) (u : U → ℝ),
    (∑ x ∈ T, u x ^ 2) = 1 ∧ d ≤ ∑ x ∈ T, u x * ∑ y ∈ T, R.H 1 x y * u y

lemma on_subset (T : Finset U) (g : U → ℝ) :
    (∑ x : T, g x) = ∑ x ∈ T, g x := by
  rw [univ_eq_attach, sum_attach]

lemma compress (hR : R.TopOne) {d : ℝ} (hd : 1/2 ≤ d) (hd' : d < 1) :
    ∃ (S : Finset U) (c : Compression S),
      (∀ x y, c.Q x y = R.H 1 x y) ∧ d ≤ c.lam := by
  classical
  obtain ⟨T,u,hu,hdu⟩ := hR d hd'
  let Q : T → T → ℝ := fun x y => R.H 1 x y
  have hQ (x y : T) : 0 ≤ Q x y := R.nonneg _ _ _
  have hs (x y : T) : Q x y = Q y x := R.symm _ _ _
  have ht (v : U → ℝ) :
      form Q (fun x => v x) (fun x => v x) =
        ∑ x ∈ T, v x * ∑ y ∈ T, R.H 1 x y * v y := by
    rw [form, ← on_subset T (fun x => v x * ∑ y ∈ T, R.H 1 x y * v y)]
    apply sum_congr rfl
    intro x _
    exact congrArg (v x * ·) (on_subset T (fun y => R.H 1 x y * v y))
  have hu' : size (fun x : T => u x) = 1 :=
    (on_subset T (fun x => u x ^ 2)).trans hu
  obtain ⟨f,hf,hpos,hm⟩ := max_vector Q hQ hu'
  let F := Function.extend (fun x : T => (x : U)) f (fun _ => 0)
  have hF (x : T) : F x = f x := Subtype.val_injective.extend_apply _ _ _
  have hnorm : (∑ x ∈ T, F x ^ 2) = 1 := by
    rw [← on_subset T (fun x => F x ^ 2)]
    simp only [hF]
    exact hf
  have he : form Q f f = ∑ x ∈ T, F x * ∑ y ∈ T, R.H 1 x y * F y := by
    simpa only [hF] using ht F
  have hl : form Q f f ≤ 1 :=
    he.le.trans ((R.contraction 1 T F).trans_eq hnorm)
  have hdq : d ≤ form Q f f :=
    (hdu.trans_eq (ht u).symm).trans (hm _ hu')
  let S := T.filter (fun x => 0 < F x)
  have hkeep (g : U → ℝ) (hg : ∀ x, F x = 0 → g x = 0) :
      (∑ x : S, g x) = ∑ x ∈ T, g x := by
    rw [on_subset]
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hx'
    have hp : 0 ≤ F x := (hF ⟨x,hx⟩).symm ▸ hpos ⟨x,hx⟩
    exact hg x (le_antisymm (not_lt.mp fun h => hx' (mem_filter.mpr ⟨hx,h⟩)) hp)
  have hS (x : S) : 0 < F x := (mem_filter.mp x.property).2
  have heig (x : S) : (∑ y : S, R.H 1 x y * F y) = form Q f f * F x := by
    let v : T := ⟨x.val, (mem_filter.mp x.property).1⟩
    rw [hkeep (fun y => R.H 1 x y * F y) (by intro y hy; simp only [hy, mul_zero]),
      ← on_subset T (fun y => R.H 1 x y * F y)]
    change (∑ y : T, Q v y * F y) = form Q f f * F v
    simp only [hF]
    exact eigenvector Q hQ hs hf hl hm v
  let c : Compression S := {
    Q := fun x y => R.H 1 x y
    f := fun x => F x
    lam := form Q f f
    nonneg := fun _ _ => R.nonneg _ _ _
    symm := fun _ _ => R.symm _ _ _
    pos := hS
    norm := (hkeep (fun x => F x ^ 2) (by intro x hx; simp [hx])).trans hnorm
    half := hd.trans hdq
    le_one := hl
    eigen := heig }
  exact ⟨S,c,fun _ _ => rfl,hdq⟩

/-- The operator estimate in finite-test form. No sequence of finite
eigenvectors, path law, maximal estimate or tail recurrence is required
as input. The diagonal is assumed to be nonincreasing. -/
theorem decay (o : U) (hR : R.TopOne) (hmono : Antitone a)
    (hs : 0 < s) (hb : 0 < b) :
    Summable a ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n →
      (∑' i : ℕ, a (n+i)) ≤ D / √n ∧ a n ≤ 4 * D / ((n : ℝ) * √n) := by
  let d : ℕ → ℝ := fun l => 1 - (1 / ((l : ℝ)+1)) / 2
  have hd (l : ℕ) : 1/2 ≤ d l := by
    have h : 1 / ((l : ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) l])
    unfold d
    linarith
  have hd' (l : ℕ) : d l < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto d atTop (𝓝 1) := by
    have h : Tendsto (fun l : ℕ => 1 / ((l : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_div, sub_zero] using (h.div_const 2).const_sub 1
  choose S c hc hlow using fun l => R.compress hR (hd l) (hd' l)
  have hl : Tendsto (fun l => (c l).lam) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hlow
      (fun l => (c l).le_one)
  have hB : 0 ≤ B := by simpa only [sum_empty] using R.rows o ∅
  exact Compression.decay c (fun l =>
    R.ambient (c l) (Function.Embedding.subtype (fun x => x ∈ S l)) (hc l) hs) hl
      (R.a_nonneg o) (R.a_le_one o) hmono hs hb hB

end PowerKernel
end RandomWalks
