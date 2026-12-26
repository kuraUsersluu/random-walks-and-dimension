import RandomWalks.GainTests
import RandomWalks.WalkDistance

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Mean distance from first-step information. -/

variable {G : Type*} [Group G] {μ : Law G} (d : WordLength G)

lemma letter_bound (x z : G) : |(d.len z : ℝ) - d.len (x⁻¹*z)| ≤ d.len x := by
  have hu := d.mul x (x⁻¹*z)
  have hl := d.mul x⁻¹ z
  rw [mul_inv_cancel_left] at hu
  rw [d.inv] at hl
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega : _)

/-- Test the gain with the change in distance under removal of the first letter. -/
lemma drift_gain (h : μ.Symmetric) {K : ℝ} (hk : 0 < K)
    (hs : ∀ x ∈ μ.supp, (d.len x:ℝ) ≤ K) (n : ℕ) :
    (μ.drift d (n+2) - μ.drift d n)^2 ≤ 8*K^2 * μ.mutualInfo n := by
  let f (x z : G) := ((d.len z:ℝ) - d.len (x⁻¹*z))/K
  let a (x : G) := (μ.walk n).avg (fun y => f x (x*y)) -
      (μ.prod (μ.walk n)).avg (f x)
  have bound : μ.avg a ^ 2 ≤ 8 * μ.mutualInfo n := by
    apply (μ.avg_square a).trans
    unfold mutualInfo
    rw [←avg_smul]
    refine μ.avg_mono fun x hx => μ.test_square _ hx (f := f x) ?_
    intro z
    rw [show f x z = _ from rfl,abs_div,abs_of_pos hk,div_le_iff₀ hk,one_mul]
    exact (letter_bound d x z).trans (hs x hx)
  have hu : μ.avg a = (μ.drift d (n+2) - μ.drift d n)/K := by
    unfold a f
    simp only [inv_mul_cancel_left,avg_div,avg_sub,avg_const]
    rw [h.avg_inv (fun x => (μ.prod (μ.walk n)).avg (fun z => (d.len (x*z) : ℝ)))]
    unfold drift
    rw [walk,walk]
    simp only [prod_avg]
    ring
  rw [hu,div_pow,div_le_iff₀ (by positivity)] at bound
  linarith

lemma drift_zero (μ : Law G) : μ.drift d 0 = 0 := by
  simp only [drift,walk,unit_avg,d.at_one,Nat.cast_zero]

theorem drift_sum (h : μ.Symmetric) {K : ℝ} (hk : 0 < K)
    (hs : ∀ x ∈ μ.supp, (d.len x:ℝ) ≤ K) (n : ℕ) :
    (μ.drift d n + μ.drift d (n+1) - μ.drift d 1)^2 ≤
      n * (8*K^2 * (μ.walk n).entropy) := by
  let f i := μ.drift d (i+2) - μ.drift d i
  have htel : ∑ i ∈ range n, f i = μ.drift d n + μ.drift d (n+1) - μ.drift d 1 := by
    have e : f = fun i => (μ.drift d (i+1) + μ.drift d (i+1+1)) -
        (μ.drift d i + μ.drift d (i+1)) := by funext i; unfold f; ring
    rw [e,sum_range_sub (fun i => μ.drift d i + μ.drift d (i+1)),drift_zero,zero_add]
  have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,htel] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←μ.information_sum,mul_sum]
  exact sum_le_sum fun i _ => drift_gain d h hk hs i

theorem drift_bound (h : μ.Symmetric) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, μ.drift d n ^ 2 ≤ C * (1+n * (μ.walk n).entropy) := by
  obtain ⟨K,hK⟩ := (μ.supp.finite_toSet.image (fun x => (d.len x:ℝ))).bddAbove
  let M := |K|+1
  have hm : 0 < M := by unfold M; positivity
  have hs : ∀ x ∈ μ.supp, (d.len x:ℝ) ≤ M := by
    intro x hx
    apply (hK (Set.mem_image_of_mem _ hx)).trans
    change K ≤ |K|+1
    linarith [le_abs_self K]
  have h1 : μ.drift d 1 ≤ M := by rw [drift,walk_one]; exact μ.avg_le hs
  refine ⟨16*M^2,by positivity,fun n => ?_⟩
  have hp := μ.drift_nn d n
  have hsum := drift_sum d h hm hs n
  have h2 : μ.drift d n ≤ M + |μ.drift d n + μ.drift d (n+1) - μ.drift d 1| := by
    linarith [le_abs_self (μ.drift d n + μ.drift d (n+1) - μ.drift d 1),
      μ.drift_nn d (n+1)]
  have hh := pow_le_pow_left₀ hp h2 2
  rw [add_sq,sq_abs] at hh
  have hv := sq_nonneg (M - |μ.drift d n + μ.drift d (n+1) - μ.drift d 1|)
  rw [sub_sq,sq_abs] at hv
  nlinarith only [hsum,hh,hv,sq_nonneg M]

end RandomWalks.Law
