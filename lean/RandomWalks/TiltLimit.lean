import RandomWalks.FullPower

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Tilt

/-! The finite exponential tilt is indexed by the left endpoint n of
the final ratio. Its last summation index is n+1. -/

def finiteSum (a : Seq) (n : ℕ) : ℝ := cumul (b a n) (n+1)

def SmallTail (a : Seq) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop, cumul (beyond m (b a n)) (n+1) ≤ ε

variable {a : Seq} (h : Moments a) {i j k m n : ℕ}
include h

theorem b_le (hjk : j ≤ k) (i : ℕ) : b a k i ≤ b a j i :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (h.slope hjk) (Nat.cast_nonneg i))) (h.pos _).le

theorem a_le (n i : ℕ) : a i ≤ b a n i :=
  le_mul_of_one_le_right (h.pos _).le (one_le_exp_iff.mpr
    (mul_nonneg (Nat.cast_nonneg _) (d_nonneg h _)))

theorem b_end (n : ℕ) : b a n (n+1) = b a n n := by
  rw [← log_injOn_pos.eq_iff (b_pos h _ _) (b_pos h _ _),log_b h,log_b h,Nat.cast_succ]
  linarith only [log_d h n]

theorem b_early_full (hi : i ≤ j) (hj : j ≤ n+1) : b a n j ≤ b a n i := by
  rcases le_or_gt j n with hj' | hj'
  · exact b_early_mono h hi hj'
  · rw [show j = n+1 by omega,b_end h]
    exact b_min h n i

theorem times_bridge (hi : i ≤ n) :
    b a n i * a n ≤ a i * a (n-i) ∧
    a i * a (n-i) ≤ b a (n-i) i * a n := by
  have t := secant h (Nat.sub_le n i)
  rw [Nat.cast_sub hi] at t
  have u (j : ℕ) : log (b a j i * a n) = log (a i) + i*d a j + log (a n) := by
    rw [log_mul (b_pos h _ _).ne' (h.pos _).ne',log_b h]
  rw [← log_le_log_iff (mul_pos (b_pos h _ _) (h.pos _)) (mul_pos (h.pos _) (h.pos _)),
    ← log_le_log_iff (mul_pos (h.pos _) (h.pos _)) (mul_pos (b_pos h _ _) (h.pos _)),
    u,u,log_mul (h.pos _).ne' (h.pos _).ne']
  constructor <;> linarith only [t.1,t.2]

omit h in
theorem fixed_prefix (hd : Tendsto (d a) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => cumul (b a n) m) atTop (𝓝 (cumul a m)) := by
  unfold cumul
  apply tendsto_finset_sum
  intro i _
  simpa only [mul_zero,exp_zero,mul_one,b,Function.comp_def] using
    (((Real.continuous_exp.tendsto _).comp (hd.const_mul (i:ℝ))).const_mul (a i))

theorem limit_iff_small (hd : Tendsto (d a) atTop (𝓝 0)) (hs : Summable a) :
    Tendsto (finiteSum a) atTop (𝓝 (∑' i, a i)) ↔ SmallTail a := by
  have lim := cumul_limit hs.hasSum
  constructor
  · intro ht ε he
    filter_upwards [lim.eventually_const_lt (sub_lt_self _ he)] with m hm
    have t := ht.sub (fixed_prefix hd m)
    filter_upwards [t.eventually_lt_const (show (∑' i, a i)-cumul a m < ε by linarith),
      eventually_ge_atTop m] with n hn hmn
    rw [cumul_beyond (by omega : m ≤ n+1)]
    exact hn.le
  · intro ht
    apply tendsto_order.mpr
    constructor
    · intro y hy
      filter_upwards [lim.eventually_const_lt hy] with n hn
      apply hn.trans_le
      exact (cumul_mono (fun i => (h.pos i).le) (Nat.le_succ n)).trans
        (sum_le_sum fun i _ => a_le h n i)
    · intro y hy
      let ε := (y-(∑' i, a i))/2
      have he : 0 < ε := half_pos (sub_pos.mpr hy)
      obtain ⟨m,hm⟩ := (ht ε he).exists
      have hm' : cumul a m < y-ε := by
        unfold ε
        linarith only [hy,cumul_le (fun i => (h.pos i).le) hs.hasSum m]
      filter_upwards [hm,(fixed_prefix hd m).eventually_lt_const hm',eventually_ge_atTop m]
        with n hn hn' hmn
      rw [cumul_beyond (by omega : m ≤ n+1)] at hn
      unfold finiteSum
      linarith only [hn,hn']

omit h in
theorem tail_interval (u : Seq) (hm : m ≤ n) :
    cumul (beyond m u) n = ∑ i ∈ Ico (m+1) (n+1), u i := by
  rw [cumul_beyond hm,cumul,cumul,← sum_range_add_sum_Ico u (Nat.succ_le_succ hm)]
  ring

omit h in
/-- A final block of decreasing weights is bounded by a multiple
of the preceding block if their lengths are comparable. -/
theorem tail_factor {u : Seq} (hu : ∀ i, 0 ≤ u i) (hm : m ≤ j) (hj : j ≤ n)
    (hmono : ∀ i k, i ≤ k → k ≤ n → u k ≤ u i) {B : ℕ}
    (hB : n-j ≤ B*(j-m)) :
    cumul (beyond m u) n ≤ (1+(B:ℝ)) * cumul (beyond m u) j := by
  have lo : ((j-m : ℕ):ℝ)*u j ≤ cumul (beyond m u) j := by
    rw [tail_interval u hm]
    have t := sum_le_sum (s := Ico (m+1) (j+1)) (f := fun _ => u j)
      (g := u) (fun i hi => hmono i j (Nat.le_of_lt_succ (mem_Ico.mp hi).2) hj)
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_add_right] using t
  have up : cumul (beyond j u) n ≤ ((n-j : ℕ):ℝ)*u j := by
    rw [tail_interval u hj]
    have t := sum_le_sum (s := Ico (j+1) (n+1)) (f := u)
      (g := fun _ => u j) (fun i hi => hmono j i (by have := (mem_Ico.mp hi).1; omega)
      (Nat.le_of_lt_succ (mem_Ico.mp hi).2))
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_add_right] using t
  have hb : ((n-j : ℕ):ℝ) ≤ (B:ℝ)*((j-m : ℕ):ℝ) := by exact_mod_cast hB
  rw [cumul_beyond hm] at lo
  rw [cumul_beyond hj] at up
  rw [cumul_beyond (hm.trans hj),cumul_beyond hm]
  linarith only [up,mul_le_mul_of_nonneg_right hb (hu j),
    mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg B)]

omit h in
theorem small_of_middle {p : Seq} (hp : ∀ i, 0 ≤ p i)
    (ha : Moments (fun i => p (2*i))) (hs : SmallMiddle p) :
    SmallTail (fun i => p (2*i)) := by
  let a : Seq := fun i => p (2*i)
  intro ε he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hs (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop J] with m hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hJ m hm)
  filter_upwards [eventually_ge_atTop (N+8*m+16)] with n hn
  have t := hN (2*n) (by omega) (ha.pos n)
  have u : cumul (beyond m (b a n)) (n/2) * a n ≤
      conv (beyond m p) (beyond m p) (2*n) := by
    let F := fun i => beyond m p i * beyond m p (2*n-i)
    rw [tail_interval _ (by omega : m ≤ n/2),sum_mul]
    apply le_trans (b := ∑ i ∈ Ico (m+1) (n/2+1), F (2*i))
    · refine sum_le_sum fun i hi => ?_
      rw [mem_Ico] at hi
      unfold F
      rw [beyond_eq (by omega : m < 2*i),beyond_eq (by omega : m < 2*n-2*i),
        ← Nat.mul_sub_left_distrib]
      exact (times_bridge ha (show i ≤ n by omega)).1
    · rw [← sum_image (show Set.InjOn (fun i : ℕ => 2*i)
        (Ico (m+1) (n/2+1) : Set ℕ) from fun i _ j _ hij => by dsimp at hij; omega)]
      refine sum_le_sum_of_subset_of_nonneg ?_
        (fun i _ _ => mul_nonneg (beyond_nonneg hp m _) (beyond_nonneg hp m _))
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
  have up : cumul (beyond m (b a n)) (n/2) ≤ ε/4 :=
    (mul_le_mul_iff_left₀ (ha.pos n)).mp (u.trans t)
  have f := tail_factor (fun i => (b_pos ha n i).le)
    (by omega : m ≤ n/2) (by omega : n/2 ≤ n+1)
    (fun _ _ hi hj => b_early_full ha hi hj) (B := 3) (by omega)
  change cumul (beyond m (b a n)) (n+1) ≤ ε
  change cumul (beyond m (b a n)) (n+1) ≤
    (1+(3:ℕ):ℝ) * cumul (beyond m (b a n)) (n/2) at f
  norm_num at f
  linarith only [f,up]

end Tilt
end RandomWalks
