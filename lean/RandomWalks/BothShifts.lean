import RandomWalks.FirstLimit
import RandomWalks.MiddleCriterion

open Filter Finset
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Killed

/-! Fixed-shift estimates in both directions for the full and killed
operators, including walks with no return at odd lengths. -/

open HilbertKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : E →L[ℝ] E} {v : E} {p f : Seq}

theorem backward_iterate (hf : ∀ n, 0 ≤ f n) {s : ℕ}
    (hs : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, r * f (n-s) ≤ f n)
    (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f (n-s*k) ≤ f n := by
  induction k generalizing r with
  | zero =>
    simp only [mul_zero,Nat.sub_zero]
    exact Eventually.of_forall fun n => mul_le_of_le_one_left (hf n) h1.le
  | succ k ih =>
    let t := (1+r)/2
    have tp : 0 < t := by unfold t; linarith
    have tl : t < 1 := by unfold t; linarith
    have rt : r ≤ t*t := by unfold t; nlinarith only [sq_nonneg (1-r)]
    filter_upwards [ih tp tl,(tendsto_sub_atTop_nat (s*k)).eventually (hs t tp tl)] with n h u
    change t * f (n-s*k-s) ≤ f (n-s*k) at u
    rw [Nat.mul_succ, ← Nat.sub_sub]
    linarith only [h,mul_le_mul_of_nonneg_left u tp.le,
      mul_le_mul_of_nonneg_right rt (hf (n-s*k-s))]

variable (hk : K.IsSymmetric) (hc : ∀ x, ‖K x‖ ≤ ‖x‖)
  (hf : ∀ n, 0 ≤ f n) (hm : ∀ n, f (n+2) = moment K v n)
  (hr : ∀ z : ℝ, 1 < z → ¬ Summable (reweight z f))

include hk hc hf hm hr

theorem backward_even (hz : ∀ k, f (2*k+1) = 0)
    (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f (n-2) ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (even_ratio hk hc hf hm hr h0 h1)
  filter_upwards [eventually_ge_atTop (2*N+4)] with n hn
  obtain ⟨m,he⟩ := Nat.even_or_odd' n
  rcases he with he | he
  · rw [show n-2 = 2*(m-2)+2 by omega,show n = 2*(m-2+1)+2 by omega]
    exact hN _ (by omega)
  · rw [show n-2 = 2*(m-1)+1 by omega,he,hz,hz,mul_zero]

theorem backward_one {c : ℝ} (hg : Gap K c) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    ∀ᶠ n in atTop, r * f (n-1) ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((even_ratio hk hc hf hm hr h0 h1).and
    (odd_lower hk hc hf hm hr hg hc0 hc1 h0 h1))
  filter_upwards [eventually_ge_atTop (2*N+4)] with n hn
  obtain ⟨m,he⟩ := Nat.even_or_odd' n
  rcases he with he | he
  · rw [show n-1 = 2*(m-2)+1+2 by omega,show n = 2*(m-2+1)+2 by omega]
    exact (mul_le_mul_of_nonneg_left (odd_upper hk hc hm (m-2)) h0.le).trans
      (hN _ (by omega)).1
  · rw [show n-1 = 2*(m-1)+2 by omega,show n = 2*(m-1)+1+2 by omega]
    exact (hN _ (by omega)).2

theorem shifts_gap (p : Seq) {c : ℝ} (hg : Gap K c) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    FixedShift p f := by
  intro i _ r h0 h1
  have u := shift_iterate hf (fun _ a b => one_shift hk hc hf hm hr hg hc0 hc1 a b) i h0 h1
  have t := backward_iterate hf (backward_one hk hc hf hm hr hg hc0 hc1) i h0 h1
  rw [one_mul] at t
  exact u.and t

theorem shifts_even (hp : ∀ k, p (2*k+1) = 0) (hz : ∀ k, f (2*k+1) = 0) :
    FixedShift p f := by
  intro i hi r h0 h1
  obtain ⟨j,hj⟩ := Nat.even_or_odd' i
  rcases hj with rfl | rfl
  · filter_upwards [even_shift hk hc hm hz j,
      backward_iterate hf (backward_even hk hc hf hm hr hz) j h0 h1] with n hn hu
    exact ⟨(mul_le_of_le_one_left (hf _) h1.le).trans hn,hu⟩
  · exact False.elim (hi.ne (hp j).symm)

omit hk hc hf hm hr

variable {V : Type*} {e : V → E} {P : E →L[ℝ] E} {o : V}
    (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ HilbertKernel.entry e P x y)
    (ht : Transitive e P o)

include he hb hP hn ht

theorem both_shifts (h1 : ‖P‖ = 1) (hp : Summable (moment P (e o))) :
    FixedShift (moment P (e o)) (moment P (e o)) ∧
    FixedShift (moment P (e o)) (first P (e o)) := by
  have hv := he.norm_eq_one o
  have h := renewal he hb hn o
  have hk' := kill_symm hP (e o)
  have hc' (x : E) : ‖kill P (e o) x‖ ≤ ‖x‖ := by
    simpa only [h1,one_mul] using kill_norm (P := P) hv x
  have hcp (x : E) : ‖P x‖ ≤ ‖x‖ := by simpa only [h1,one_mul] using P.le_opNorm x
  have hm' := first_moment hP hv
  have hmp (n : ℕ) : moment P (e o) (n+2) = moment P (P (e o)) n := reduce_two hP _ _
  have rp := full_radius he hb hP ht h1
  have rf := h.first_radius hp rp
  by_cases ho : ∃ k, 0 < moment P (e o) (2*k+1)
  · obtain ⟨k,hu⟩ := ho
    obtain ⟨c,cp,cl,hg⟩ := gap_root h1 hu (gap_power he hb hn h1 ht (2*k+1))
    exact ⟨shifts_gap hP hcp h.p_nonneg hmp rp _ hg cp cl,
      shifts_gap hk' hc' h.f_nonneg hm' rf _ (gap_kill hv cl hg) cp cl⟩
  · push Not at ho
    have zp (k : ℕ) := le_antisymm (ho k) (h.p_nonneg _)
    have zf (k : ℕ) := le_antisymm ((h.first_le _).trans (ho k)) (h.f_nonneg _)
    exact ⟨shifts_even hP hcp h.p_nonneg hmp rp zp zp,
      shifts_even hk' hc' h.f_nonneg hm' rf zp zf⟩

theorem unit_limit_iff (h1 : ‖P‖ = 1) (hp : Summable (moment P (e o))) :
    Tendsto (fun n => first P (e o) n / moment P (e o) n)
      (atTop ⊓ principal {n | 0 < moment P (e o) n})
      (𝓝 ((1 / ∑' n, moment P (e o) n)^2)) ↔ SmallMiddle (moment P (e o)) := by
  have h := renewal he hb hn o
  obtain ⟨hl,hf'⟩ := h.critical_mass hp
  obtain ⟨u,v⟩ := both_shifts he hb hP hn ht h1 hp
  exact h.limit_iff_middle u v hl hf'

end Killed
end RandomWalks
