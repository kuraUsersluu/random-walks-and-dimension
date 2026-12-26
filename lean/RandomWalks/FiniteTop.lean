import RandomWalks.PowerRestriction

open Finset Filter
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks
namespace FiniteTop

/-!
An elementary variational argument on a finite set. Taking absolute
values and restricting to positive coordinates avoids irreducibility.
-/

variable {V : Type*} [Fintype V] (Q : V → V → ℝ)

def form (f g : V → ℝ) : ℝ := ∑ x, f x * ∑ y, Q x y * g y

def size (f : V → ℝ) : ℝ := ∑ x, f x ^ 2

lemma form_add_left (f g h : V → ℝ) :
    form Q (f + g) h = form Q f h + form Q g h := by
  simp only [form, Pi.add_apply, add_mul, sum_add_distrib]

lemma form_comm (hs : ∀ x y, Q x y = Q y x) (f g : V → ℝ) :
    form Q f g = form Q g f := by
  simp only [form, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [hs x y]
  ring

lemma form_abs (hq : ∀ x y, 0 ≤ Q x y) (f : V → ℝ) :
    form Q f f ≤ form Q (fun i => |f i|) (fun i => |f i|) := by
  simp only [form, mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  exact (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hq x y)])

lemma size_compact : IsCompact {f : V → ℝ | size f = 1} := by
  have ht : IsCompact {f : V → ℝ | ∀ i, f i ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hc : Continuous (fun f : V → ℝ => size f) :=
    continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  apply ht.of_isClosed_subset (isClosed_eq hc continuous_const)
  intro f h i
  have h' : f i ^ 2 ≤ (1 : ℝ) :=
    (single_le_sum (fun j _ => sq_nonneg (f j)) (mem_univ i)).trans_eq h
  exact ⟨by nlinarith, by nlinarith⟩

lemma form_continuous : Continuous (fun f => form Q f f) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).mul
    (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))

lemma max_vector (hq : ∀ x y, 0 ≤ Q x y) {u : V → ℝ} (hu : size u = 1) :
    ∃ f : V → ℝ, size f = 1 ∧ (∀ i, 0 ≤ f i) ∧
      ∀ g : V → ℝ, size g = 1 → form Q g g ≤ form Q f f := by
  obtain ⟨v, hv, hm⟩ := size_compact.exists_isMaxOn ⟨u, hu⟩ (form_continuous Q).continuousOn
  refine ⟨fun i => |v i|, ?_, fun i => abs_nonneg _, ?_⟩
  · simpa only [size, sq_abs] using (show size v = 1 from hv)
  · intro g hg
    exact (hm (show g ∈ {f : V → ℝ | size f = 1} from hg)).trans (form_abs Q hq v)

lemma all_bound {l : ℝ} (hm : ∀ f : V → ℝ, size f = 1 → form Q f f ≤ l)
    (f : V → ℝ) : form Q f f ≤ l * size f := by
  have hn : 0 ≤ size f := sum_nonneg fun i _ => sq_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · have hf (i : V) : f i = 0 := by
      have hi : f i ^ 2 ≤ 0 :=
        (single_le_sum (fun j _ => sq_nonneg (f j)) (mem_univ i)).trans_eq hz.symm
      nlinarith
    simp [form, size, hf]
  let t := (√(size f))⁻¹
  have ht : t^2 * size f = 1 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  let g : V → ℝ := fun x => t * f x
  have hg : size g = 1 := by
    simp only [size, g, mul_pow, ← mul_sum]
    exact ht
  have he : form Q g g = t^2 * form Q f f := by
    unfold form g
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have ha := mul_le_mul_of_nonneg_right (hm g hg) hp.le
  rwa [he, mul_right_comm, ht, one_mul] at ha

/-- Perturb one coordinate by its eigenvalue residual. The inequality
at this vector forces the square of the residual to vanish. -/
lemma eigenvector (hq : ∀ x y, 0 ≤ Q x y) (hs : ∀ x y, Q x y = Q y x)
    {f : V → ℝ} (hf : size f = 1) (hl : form Q f f ≤ 1)
    (hm : ∀ g : V → ℝ, size g = 1 → form Q g g ≤ form Q f f) (i : V) :
    (∑ j, Q i j * f j) = form Q f f * f i := by
  classical
  let l := form Q f f
  let t := (∑ j, Q i j * f j) - l * f i
  let d : V → ℝ := fun j => if i = j then t else 0
  have hd (g : V → ℝ) : form Q d g = t * ∑ j, Q i j * g j := by
    simp [form, d, ite_mul]
  have hdd : 0 ≤ form Q d d := by
    rw [hd]
    simp only [d, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [mul_left_comm]
    exact mul_nonneg (hq _ _) (mul_self_nonneg _)
  have hi : form Q (f+d) (f+d) = l + 2*t*(∑ j, Q i j * f j) + form Q d d := by
    rw [form_add_left, form_comm Q hs f, form_comm Q hs d (f+d),
      form_add_left, form_add_left, form_comm Q hs f d, hd f]
    unfold l
    ring
  have he : size (f+d) = 1 + 2*t*f i + t^2 := by
    have hu : size (f+d) = size f + ∑ j, (if i = j then 2*t*f i + t^2 else 0) := by
      rw [size, size, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hj : i = j
      · subst j
        simp [d]
        ring
      · simp [d, hj]
    rw [hu, hf]
    simp only [sum_ite_eq, mem_univ, if_true]
    ring
  have h := all_bound Q hm (f+d)
  rw [hi, he] at h
  change (∑ j, Q i j * f j) = l * f i
  change l ≤ 1 at hl
  change l + 2*t*(∑ j, Q i j * f j) + form Q d d ≤ l * (1 + 2*t*f i+t^2) at h
  have heq : (∑ j, Q i j * f j) = t + l * f i := by unfold t; ring
  rw [heq] at h
  have hz : t^2 ≤ 0 := by
    linarith only [h, hdd, mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  rw [heq, show t = 0 by nlinarith only [hz], zero_add]

end FiniteTop
end RandomWalks
