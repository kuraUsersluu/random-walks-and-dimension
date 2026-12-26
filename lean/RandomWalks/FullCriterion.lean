import RandomWalks.Midpoint
import RandomWalks.FirstWalk

open Filter Finset
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks

/-- Explicit expected visit count strictly between the two cuts,
conditional on a return at time n whenever p n > 0. -/
def middleVisits (p : Seq) (m n : ℕ) : ℝ :=
  ∑ i ∈ Ioo m (n-m), p i * p (n-i) / p n

theorem middleVisits_eq (p : Seq) (m n : ℕ) :
    middleVisits p m n = conv (beyond m p) (beyond m p) n / p n := by
  unfold middleVisits conv
  rw [← sum_div]
  congr 1
  have h : Ioo m (n-m) ⊆ range (n+1) := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_range]
    omega
  apply Eq.trans _ (sum_subset h ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_Ioo] at hi
    rw [beyond_eq hi.1,beyond_eq (by omega : m < n-i)]
  · intro i hi hu
    rw [mem_Ioo] at hu
    rcases le_or_gt i m with hi' | hi'
    · rw [beyond_zero hi',zero_mul]
    · rw [beyond_zero (by omega : n-i ≤ m),mul_zero]

theorem middleVisits_iff (p : Seq) :
    SmallMiddle p ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ᶠ n in atTop ⊓ principal {n | 0 < p n}, middleVisits p m n ≤ ε := by
  have ht (ε : ℝ) (m n : ℕ) :
      (0 < p n → conv (beyond m p) (beyond m p) n ≤ ε*p n) ↔
      (n ∈ {n | 0 < p n} → middleVisits p m n ≤ ε) := by
    rw [middleVisits_eq]
    exact ⟨fun h hn => (div_le_iff₀ hn).mpr (h hn),fun h hn => (div_le_iff₀ hn).mp (h hn)⟩
  unfold SmallMiddle
  simp_rw [eventually_inf_principal, ht]

namespace HilbertKernel

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E} {o : V}
    (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ entry e P x y)
    (ht : Transitive e P o)
include he hb hP hn ht

theorem unit_summable (h1 : ‖P‖ = 1) (hs : Summable (midpoint (moment P (e o)))) :
    Summable (moment P (e o)) := by
  let p := moment P (e o)
  have pos (i : ℕ) : 0 ≤ p i := nonneg_pow he hb hn i o o
  have ha : Tilt.Moments (fun i => p (2*i)) := by
    simpa only [p,moment,entry,h1,one_pow,div_one] using
      (normalized_even he hb hP ht (by rw [h1]; exact zero_lt_one)).1
  have se : Summable (fun i => p (2*i)) := by
    refine Summable.of_nonneg_of_le (fun i => pos _) ?_ hs
    intro i
    change p (2*i) ≤ p (2*i)^2 / p (4*i)
    rw [show 4*i = 2*(2*i) by omega, le_div_iff₀ (ha.pos (2*i)), sq]
    exact mul_le_mul_of_nonneg_left (ha.mono (show i ≤ 2*i by omega)) (pos _)
  apply Summable.even_add_odd se
  refine Summable.of_nonneg_of_le (fun i => pos _) ?_ se
  intro i
  simpa only [p,moment,entry,h1,one_mul] using odd_bound (e := e) hP o i

theorem unit_full_limit (h1 : ‖P‖ = 1) (hs : Summable (midpoint (moment P (e o)))) :
    Summable (moment P (e o)) ∧ SmallMiddle (moment P (e o)) ∧
    Tendsto (fun n => Killed.first P (e o) n / moment P (e o) n)
      (atTop ⊓ principal {n | 0 < moment P (e o) n})
      (𝓝 ((1 / ∑' n, moment P (e o) n)^2)) := by
  have hp := unit_summable he hb hP hn ht h1 hs
  have hm := unit_middle he hb hP hn ht h1 hs
  exact ⟨hp,hm,(Killed.unit_limit_iff he hb hP hn ht h1 hp).mpr hm⟩

/-- The exact criterion and the sufficient midpoint test, with the
critical parameter removed from every conditional probability. -/
theorem full_criterion (h0 : 0 < ‖P‖) :
    let p := moment P (e o)
    let f := Killed.first P (e o)
    let lim := Tendsto (fun n => f n / p n) (atTop ⊓ principal {n | 0 < p n})
      (𝓝 ((1 / ∑' n, reweight ‖P‖⁻¹ p n)^2))
    (Summable (reweight ‖P‖⁻¹ p) → (lim ↔ SmallMiddle p)) ∧
    (Summable (midpoint p) → Summable (reweight ‖P‖⁻¹ p) ∧ SmallMiddle p ∧ lim) := by
  let z := ‖P‖⁻¹
  have hz := inv_pos.mpr h0
  have eq (x y : V) : entry e (z • P) x y = z * entry e P x y := by
    rw [entry, ContinuousLinearMap.smul_apply, real_inner_smul_right,entry]
  have htr : Transitive e (z • P) o := by
    intro x
    obtain ⟨g,hg,hu⟩ := ht x
    exact ⟨g,hg,fun y w => by rw [eq,eq,hu]⟩
  have hsym : (z • P).IsSymmetric := by
    intro x y
    change ⟪(z • P) x,y⟫ = ⟪x,(z • P) y⟫
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, hP.apply_clm]
  have h1 : ‖z • P‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hz.le, inv_mul_cancel₀ h0.ne']
  have hn' (x y : V) : 0 ≤ entry e (z • P) x y := by
    rw [eq]; exact mul_nonneg hz.le (hn x y)
  have u := Killed.unit_limit_iff he hb hsym hn' htr h1
  have v := unit_full_limit he hb hsym hn' htr h1
  have ratio : (fun n => reweight z (Killed.first P (e o)) n / reweight z (moment P (e o)) n) =
      fun n => Killed.first P (e o) n / moment P (e o) n :=
    funext fun n => mul_div_mul_right _ _ (pow_pos hz n).ne'
  have support : {n | 0 < reweight z (moment P (e o)) n} = {n | 0 < moment P (e o) n} :=
    Set.ext fun n => mul_pos_iff_of_pos_right (pow_pos hz n)
  rw [Killed.first_scale,Killed.moment_scale,ratio,support,middle_weight hz] at u
  rw [Killed.first_scale,Killed.moment_scale,ratio,support,middle_weight hz,midpoint_weight hz] at v
  exact ⟨u,v⟩

end HilbertKernel
end RandomWalks
