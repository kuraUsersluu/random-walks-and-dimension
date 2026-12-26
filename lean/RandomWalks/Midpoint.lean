import RandomWalks.BothShifts
import RandomWalks.SlowVariation

open Filter Finset Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks

/-- The conditional probability of a midpoint visit on a bridge of
length 4i. This definition also applies to normalized coefficients. -/
def midpoint (p : Seq) : Seq := fun i => p (2*i)^2 / p (4*i)

/-- A summable envelope on the first half controls the expected number
of visits in the middle, by reflection. -/
theorem middle_of_envelope {p w : Seq} (hw : ∀ i, 0 ≤ w i)
    (hs : Summable w) (hb : ∀ᶠ n in atTop, 0 < p n →
      ∀ i, 2*i ≤ n → p i * p (n-i) ≤ w i * p n) :
    SmallMiddle p := by
  intro ε he
  have lim := cumul_limit hs.hasSum
  filter_upwards [lim.eventually_const_lt
    (sub_lt_self (∑' i, w i) (half_pos he))] with m hm
  filter_upwards [hb, eventually_ge_atTop m] with n hn hn' pn
  have term (i : ℕ) (hi : i ≤ n) :
      beyond m p i * beyond m p (n-i) ≤
      (beyond m w i + beyond m w (n-i)) * p n := by
    have hu := beyond_nonneg hw m i
    have hv := beyond_nonneg hw m (n-i)
    by_cases h : i ≤ m ∨ n-i ≤ m
    · rcases h with h | h
      · rw [beyond_zero h, zero_mul]
        exact mul_nonneg (add_nonneg hu hv) pn.le
      · rw [beyond_zero h, mul_zero]
        exact mul_nonneg (add_nonneg hu hv) pn.le
    push Not at h
    rw [beyond_eq h.1,beyond_eq h.2,beyond_eq h.1,beyond_eq h.2,add_mul]
    rcases le_or_gt (2*i) n with h' | h'
    · exact (hn pn i h').trans (le_add_of_nonneg_right (mul_nonneg (hw _) pn.le))
    · have a := hn pn (n-i) (by omega)
      rw [Nat.sub_sub_self hi, mul_comm (p (n-i))] at a
      exact a.trans (le_add_of_nonneg_left (mul_nonneg (hw _) pn.le))
  unfold conv
  apply (sum_le_sum (fun i hi => term i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [← sum_mul,sum_add_distrib]
  have eq : ∑ i ∈ range (n+1), beyond m w (n-i) = cumul (beyond m w) n := by
    simpa only [Nat.add_sub_cancel,cumul] using sum_range_reflect (beyond m w) (n+1)
  rw [eq,show (∑ i ∈ range (n+1), beyond m w i) = cumul (beyond m w) n from rfl,
    cumul_beyond hn']
  apply mul_le_mul_of_nonneg_right _ pn.le
  linarith only [hm,cumul_le hw hs.hasSum n]

/-- Odd moments can differ from the preceding even moments. A fixed
positive lower comparison on their support suffices. -/
theorem middle_of_midpoint {p : Seq} (hp : ∀ n, 0 ≤ p n)
    (ha : Tilt.Moments (fun n => p (2*n)))
    (hu : ∀ n, p n ≤ p (2*(n/2)))
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 0 < p n → p (2*(n/2)) ≤ C*p n)
    (hs : Summable (midpoint p)) : SmallMiddle p := by
  let a : Seq := fun n => p (2*n)
  obtain ⟨C,hC,h⟩ := hl
  let D := a 0 / a 1
  have dp : 0 < D := div_pos (ha.pos _) (ha.pos _)
  have next (i : ℕ) : a i ≤ D*a (i+1) := by
    rw [← div_le_iff₀ (ha.pos _)]
    exact (log_le_log_iff (div_pos (ha.pos _) (ha.pos _)) dp).mp
      (ha.slope (Nat.zero_le i))
  have sb : Summable (fun i => midpoint p (i/2)) := by
    apply Summable.even_add_odd
    · simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hs
    · simpa only [show ∀ k : ℕ, (2*k+1)/2 = k from fun k => by omega] using hs
  have bp (i : ℕ) : 0 ≤ midpoint p i := div_nonneg (sq_nonneg _) (hp _)
  apply middle_of_envelope (fun i => mul_nonneg (mul_pos dp hC).le (bp (i/2)))
    (sb.mul_left (D*C))
  filter_upwards [h] with n hn pn i hi
  have t : p (n-i) ≤ D*a (n/2-i/2) := by
    refine (hu _).trans ((next _).trans (mul_le_mul_of_nonneg_left (ha.mono ?_) dp.le))
    omega
  have u : a (i/2) * a (n/2-i/2) ≤ midpoint p (i/2) * a (n/2) := by
    have k := Tilt.bridge_majorant ha (show 2*(i/2) ≤ n/2 by omega)
    have eq : midpoint p (i/2) = a (i/2)^2 / a (2*(i/2)) := by
      unfold midpoint a
      rw [show 4*(i/2) = 2*(2*(i/2)) by omega]
    rw [eq]
    exact (div_le_iff₀ (ha.pos _)).mp k
  have v := mul_le_mul_of_nonneg_left (hn pn) (bp (i/2))
  change midpoint p (i/2) * a (n/2) ≤ _ at v
  have x : p i * p (n-i) ≤ a (i/2) * (D*a (n/2-i/2)) :=
    mul_le_mul (hu i) t (hp _) (ha.pos _).le
  linarith only [x,mul_le_mul_of_nonneg_left (u.trans v) dp.le]

theorem midpoint_weight {z : ℝ} (hz : 0 < z) (p : Seq) :
    midpoint (reweight z p) = midpoint p := by
  funext i
  unfold midpoint reweight
  rw [mul_pow, ← pow_mul,show 2*i*2 = 4*i by omega]
  exact mul_div_mul_right _ _ (pow_pos hz _).ne'

theorem middle_weight {z : ℝ} (hz : 0 < z) (p : Seq) :
    SmallMiddle (reweight z p) ↔ SmallMiddle p := by
  have b (m i : ℕ) : beyond m (reweight z p) i = beyond m p i*z^i := by
    rcases le_or_gt i m with hi | hi
    · rw [beyond_zero hi,beyond_zero hi,zero_mul]
    · rw [beyond_eq hi,beyond_eq hi,reweight]
  have a (m n : ℕ) :
      conv (beyond m (reweight z p)) (beyond m (reweight z p)) n =
      conv (beyond m p) (beyond m p) n * z^n := by
    rw [conv,conv,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [b,b,mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le (by omega)]
  have u (ε : ℝ) (m n : ℕ) :
      (0 < reweight z p n →
        conv (beyond m (reweight z p)) (beyond m (reweight z p)) n ≤ ε*reweight z p n) ↔
      (0 < p n → conv (beyond m p) (beyond m p) n ≤ ε*p n) := by
    rw [a,reweight,mul_pos_iff_of_pos_right (pow_pos hz n),←mul_assoc,
      mul_le_mul_iff_left₀ (pow_pos hz n)]
  unfold SmallMiddle
  simp_rw [u]

namespace HilbertKernel
variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : V → E} {P : E →L[ℝ] E}

lemma concat_loops (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hn : ∀ x y, 0 ≤ entry e P x y) (o : V) (i j : ℕ) :
    moment P (e o) i * moment P (e o) j ≤ moment P (e o) (i+j) := by
  have t := compose hb (P^i) (P^j) o o
  change _ ≤ ⟪e o,(P^(i+j)) (e o)⟫
  rw [pow_add]
  exact (t.summable.le_tsum o (fun y _ => mul_nonneg (nonneg_pow he hb hn i o y)
    (nonneg_pow he hb hn j y o))).trans_eq t.tsum_eq

theorem unit_middle (he : Orthonormal ℝ e)
    (hb : ∀ v : E, HasSum (fun z => ⟪e z, v⟫ • e z) v)
    (hP : P.IsSymmetric) (hn : ∀ x y, 0 ≤ entry e P x y) {o : V}
    (ht : Transitive e P o) (h1 : ‖P‖ = 1)
    (hs : Summable (midpoint (moment P (e o)))) :
    SmallMiddle (moment P (e o)) := by
  let p := moment P (e o)
  have pos (i : ℕ) : 0 ≤ p i := nonneg_pow he hb hn i o o
  have ha : Tilt.Moments (fun i => p (2*i)) := by
    simpa only [p,moment,entry,h1,one_pow,div_one] using
      (normalized_even he hb hP ht (by rw [h1]; exact zero_lt_one)).1
  apply middle_of_midpoint pos ha _ _ hs
  · intro n
    obtain ⟨k,hk⟩ := Nat.even_or_odd' n
    rcases hk with rfl | rfl
    · rw [show 2*k/2 = k by omega]
    · rw [show (2*k+1)/2 = k by omega]
      simpa only [p,moment,entry,h1,one_mul] using odd_bound (e := e) hP o k
  · by_cases h : ∃ k, 0 < p (2*k+1)
    · obtain ⟨k,hk⟩ := h
      refine ⟨max 1 (p (2*k+1))⁻¹, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
      filter_upwards [eventually_ge_atTop (2*k+1)] with n hn' pn
      obtain ⟨m,hm⟩ := Nat.even_or_odd' n
      rcases hm with rfl | rfl
      · rw [show 2*m/2 = m by omega]
        exact le_mul_of_one_le_left pn.le (le_max_left _ _)
      · rw [show (2*m+1)/2 = m by omega]
        have t := concat_loops he hb hn o (2*k+1) (2*(m-k))
        rw [show 2*k+1+2*(m-k) = 2*m+1 by omega] at t
        apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) pn.le)
        rw [le_inv_mul_iff₀ hk]
        exact (mul_le_mul_of_nonneg_left (ha.mono (Nat.sub_le m k)) hk.le).trans t
    · push Not at h
      refine ⟨1,zero_lt_one,Eventually.of_forall fun n hn' => ?_⟩
      obtain ⟨m,hm⟩ := Nat.even_or_odd' n
      rcases hm with rfl | rfl
      · rw [show 2*m/2 = m by omega,one_mul]
      · exact False.elim (hn'.not_ge (h m))

end HilbertKernel

end RandomWalks
