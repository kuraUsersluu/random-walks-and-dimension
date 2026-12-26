import RandomWalks.IntervalHeavy

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt
open ReturnTail

variable {a : Seq} (h : Moments a)

def RecordSmall (a : Seq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ n in atTop, Record a quad n →
    cumul (beyond m (b a n)) (n+1) ≤ ε

include h

theorem record_small (hs : Tendsto (d a) atTop (𝓝 0)) (hsum : Summable a)
    (hr : ∀ η : ℝ, 0 < η → ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, Record a quad n →
      late (b a (2*(n/8))) L (n/8) ≤ η*cumul (b a (2*(n/8))) (n/8)) :
    RecordSmall a := by
  intro ε he
  let U := (∑' i, a i) + 1
  have hp : 0 < U := add_pos_of_nonneg_of_pos (tsum_nonneg fun i => (h.pos i).le) zero_lt_one
  let η := ε/(33*U+ε)
  obtain ⟨L,hL,ht⟩ := hr η (by unfold η; positivity)
  let m := L-1
  have hm : m+1 = L := by omega
  have hu : cumul a m < U := lt_add_of_le_of_pos
    (cumul_le (fun i => (h.pos i).le) hsum.hasSum _) zero_lt_one
  have hf := (fixed_prefix hs m).comp Counting.Interval.eighth_tendsto
  refine ⟨m,?_⟩
  filter_upwards [ht,hf.eventually_lt_const hu,eventually_ge_atTop (16*L+32)] with n hn hw hN hrn
  let v := b a (2*(n/8))
  have e : cumul (beyond m v) (n/8) ≤ ε/33 := by
    have q := hn hrn
    rw [late,←hm,←tail_interval _ (by omega : m ≤ n/8)] at q
    change cumul (beyond m v) (n/8) ≤ η*cumul v (n/8) at q
    rw [cumul_beyond (by omega : m ≤ n/8)] at q ⊢
    change cumul v m < U at hw
    unfold η at q
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at q
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [q,mul_le_mul_of_nonneg_left hw.le he.le]
  have t := tail_factor (u := b a n) (fun i => (b_pos h _ i).le)
    (by omega : m ≤ n/8) (by omega : n/8 ≤ n+1) (fun _ _ hi hj => b_early_full h hi hj)
    (by omega : n+1-n/8 ≤ 32*(n/8-m))
  have y : cumul (beyond m (b a n)) (n/8) ≤ cumul (beyond m v) (n/8) := by
    rw [tail_interval _ (by omega : m ≤ n/8),tail_interval _ (by omega : m ≤ n/8)]
    exact sum_le_sum fun _ _ => b_le h (by omega : 2*(n/8) ≤ n) _
  norm_num at t
  linarith only [t,y,e]

theorem record_large {m k : ℕ} (hm : 2*m ≤ k) :
    k * c a k ≤ 2*cumul (beyond m (b a k)) (k+1) := by
  have t := sum_le_sum (s := Ico (m+1) (k+1+1)) (fun i _ => b_min h k i)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_add_right] at t
  have u : (k:ℝ) ≤ 2*((k+1-m : ℕ):ℝ) := by
    exact_mod_cast (show k ≤ 2*(k+1-m) by omega)
  rw [tail_interval _ (by omega : m ≤ k+1)]
  linarith only [t,mul_le_mul_of_nonneg_right u (c_pos h k).le]

omit h in
lemma power_tail {L n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n) :
    ∑ i ∈ Ico (L+1) (n+1), quad i ≤ 1/(L:ℝ) - 1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega)]
    have t : quad (n+1) ≤ 1/(n:ℝ) - 1/((n+1:ℕ):ℝ) := by
      have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [quad,Nat.cast_succ]
      field_simp
      linarith
    linarith only [t,ih]

lemma after_max {L k n : ℕ} (hL : 1 ≤ L) (hn : L ≤ n)
    (hu : ∀ i, 1 ≤ i → i ≤ n → c a i / quad i ≤ c a k / quad k) :
    cumul (beyond L (b a n)) n ≤ c a k * k^2 / L := by
  rw [tail_interval _ hn]
  have t (i : ℕ) (hi : i ∈ Ico (L+1) (n+1)) :
      b a n i ≤ c a k / quad k * quad i := by
    rw [mem_Ico] at hi
    exact (b_early h (by omega : i ≤ n)).trans ((div_le_iff₀
      (quad_pos i (by omega))).mp (hu i (by omega) (by omega)))
  apply (sum_le_sum t).trans
  rw [←mul_sum]
  have hp : 0 ≤ c a k / quad k := div_nonneg (c_pos h _).le (by unfold quad; positivity)
  have hc := (power_tail hL hn).trans (sub_le_self _ (by positivity))
  apply (mul_le_mul_of_nonneg_left hc hp).trans_eq
  simp only [quad,div_eq_mul_inv,one_mul,inv_inv]

theorem from_record {m k n : ℕ} (hm : 2*m ≤ k) (hk : 1 ≤ k) (hn : k ≤ n)
    (hu : ∀ i, 1 ≤ i → i ≤ n → c a i / quad i ≤ c a k / quad k) :
    cumul (beyond m (b a n)) n ≤ 3*cumul (beyond m (b a k)) (k+1) := by
  have t := after_max h hk hn hu
  have e : c a k * (k:ℝ)^2 / k = k*c a k := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    field_simp
  rw [e] at t
  have w : cumul (beyond m (b a n)) k ≤ cumul (beyond m (b a k)) k := by
    rw [tail_interval _ (by omega : m ≤ k),tail_interval _ (by omega : m ≤ k)]
    exact sum_le_sum fun _ _ => b_le h hn _
  have u := w.trans (cumul_mono (beyond_nonneg (fun l => (b_pos h k l).le) m)
    (Nat.le_succ k))
  rw [cumul_beyond hn] at t
  rw [cumul_beyond (by omega : m ≤ k)] at u
  rw [cumul_beyond (by omega : m ≤ n)]
  linarith only [t,u,record_large h hm]

theorem small_of_records (hr : RecordSmall a) : SmallTail a := by
  intro ε he
  obtain ⟨m,ht⟩ := hr (ε/6) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ht
  let J := K + 2*m + 1
  obtain ⟨T,hT⟩ := exists_nat_gt (c a 0 * (J:ℝ)^2 / (ε/2))
  filter_upwards [eventually_ge_atTop (T+m+1)] with L hL
  filter_upwards [eventually_ge_atTop (L+1)] with n hn
  obtain ⟨k,hk,hu⟩ := exists_max_image (Icc 1 n) (fun i => c a i / quad i)
    ⟨n,mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp hk
  have hx (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : c a i / quad i ≤ c a k / quad k :=
    hu i (mem_Icc.mpr ⟨hi,hin⟩)
  have t := tail_factor (u := b a n) (fun i => (b_pos h _ i).le)
    (by omega : L ≤ n) (Nat.le_succ n) (fun _ _ hi hj => b_early_full h hi hj)
    (by omega : n+1-n ≤ 1*(n-L))
  norm_num at t
  have goal : cumul (beyond L (b a n)) n ≤ ε/2 := by
    rcases le_or_gt J k with hj | hj
    · have hc : Record a quad k :=
        ⟨hk₀,fun i hi hik => hx i hi (hik.trans hk₁)⟩
      have u := from_record h (by omega : 2*m ≤ k) hk₀ hk₁ hx
      have v := hK k (by omega) hc
      have z := cumul_mono (fun i => (b_pos h n i).le) (by omega : m ≤ L)
      rw [cumul_beyond (by omega : m ≤ n)] at u
      rw [cumul_beyond (by omega : L ≤ n)]
      linarith only [u,v,z]
    · apply (after_max h (by omega : 1 ≤ L) (by omega : L ≤ n) hx).trans
      have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
      rw [div_le_iff₀ hp,mul_comm (ε/2),←div_le_iff₀ (by positivity : 0 < ε/2)]
      apply le_trans _ (hT.le.trans (Nat.cast_le.mpr (by omega : T ≤ L)))
      exact div_le_div_of_nonneg_right (mul_le_mul (c_antitone h (Nat.zero_le k))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hj.le) _)
        (by positivity) (c_pos h _).le) (by positivity)
  linarith only [t,goal]

end Tilt
end RandomWalks
