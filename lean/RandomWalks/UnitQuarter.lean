import RandomWalks.RecordWalk

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks

def quarter (x : ℝ) : ℝ := √(√x)

lemma quarter_fourth {x : ℝ} (hx : 0 ≤ x) : (quarter x)^4 = x := by
  rw [show 4 = 2*2 by norm_num,pow_mul,quarter,sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

lemma quarter_mono : Monotone quarter := fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt h)

lemma quarter_pos {x : ℝ} (hx : 0 < x) : 0 < quarter x := by unfold quarter; positivity

def quarterProfile (n : ℕ) : ℝ := 1/((n:ℝ)*quarter n)

theorem quarterProfile_pos (n : ℕ) (hn : 1 ≤ n) : 0 < quarterProfile n := by
  unfold quarterProfile quarter
  positivity

lemma quarterProfile_step (n : ℕ) (hn : 1 ≤ n) :
    quarterProfile n ≤ 8/quarter n - 8/quarter ((n:ℝ)+1) := by
  let u := quarter n
  let v := quarter ((n:ℝ)+1)
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have up : 0 < u := quarter_pos (by positivity)
  have vp : 0 < v := quarter_pos (by positivity)
  have huv : u ≤ v := quarter_mono (by linarith)
  have hu : u^4 = (n:ℝ) := quarter_fourth (by positivity)
  have hv : v^4 = (n:ℝ)+1 := quarter_fourth (by positivity)
  have d : v^4 + v^3*u + v^2*u^2 + v*u^3 ≤ 8*n := by
    linarith only [mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ v^3),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le huv 2) (sq_nonneg v),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le huv 3) vp.le,h,hv]
  change 1/((n:ℝ)*u) ≤ 8/u-8/v
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr huv),
    congrArg (fun z => v*z) hu,congrArg (fun z => v*z) hv]

theorem summable_quarterProfile : Summable quarterProfile := by
  apply (summable_nat_add_iff 1).mp
  have u (m : ℕ) :
      (∑ i ∈ range m, quarterProfile (i+1)) ≤ 8 - 8/quarter ((m:ℝ)+1) := by
    induction m with
    | zero => simp [quarter]
    | succ m ih =>
      have t := quarterProfile_step (m+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one] at t
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih,t]
  exact summable_of_sum_range_le (fun n => (quarterProfile_pos _ (by omega)).le)
    (fun n => (u n).trans (sub_le_self _ (by unfold quarter; positivity)))

namespace Tilt
variable {a : Seq} {n : ℕ} (h : Moments a)

include h in
lemma quarter_quad (hr : Record a quarterProfile n) : Record a quad n := by
  refine ⟨hr.1,?_⟩
  intro k hk hkn
  have eq (i : ℕ) : c a i / quad i = c a i / quarterProfile i * (quarter i)^3 := by
    rw [quad,quarterProfile,one_div,one_div,div_inv_eq_mul,div_inv_eq_mul]
    have t := quarter_fourth (Nat.cast_nonneg (α := ℝ) i)
    rw [mul_assoc,mul_assoc,←pow_succ',t]
    ring
  rw [eq,eq]
  exact mul_le_mul (hr.2 k hk hkn)
    (pow_le_pow_left₀ (by unfold quarter; positivity) (quarter_mono (Nat.cast_le.mpr hkn)) 3)
    (by unfold quarter; positivity) (div_nonneg (c_pos h _).le (quarterProfile_pos _ hr.1).le)

lemma integer_scale (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m^72 ≤ n ∧ n ≤ (2*m)^72 := by
  have e : ∃ k : ℕ, n < k^72 :=
    ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by norm_num) _)⟩
  let k := Nat.find e
  have hk : n < k^72 := Nat.find_spec e
  have hp : 2 ≤ k := by
    by_contra! hh
    have u := Nat.pow_le_pow_left (by omega : k ≤ 1) 72
    rw [one_pow] at u
    omega
  refine ⟨k-1,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min e (show k-1 < k by omega))
  · apply hk.le.trans
    exact Nat.pow_le_pow_left (by omega) _

lemma quarter_scale (x : ℝ) : quarter (x^72) = x^18 := by
  unfold quarter
  rw [show 72 = 36*2 by norm_num,pow_mul,sqrt_sq (by positivity),
    show 36 = 18*2 by norm_num,pow_mul,sqrt_sq (by positivity)]

lemma small_slope {m j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i : ℕ, 1 ≤ i → a i ≤ C / (i:ℝ)^90)
    (hm : 1 ≤ m) (hn : n ≤ (2*m)^72) (hj : j ≤ n) (hd : d a j ≤ 4/(m:ℝ))
    (h : Moments a) :
    c a n / quarterProfile n ≤ (C*exp 4)*2^90 := by
  have mp : 0 < (m:ℝ) := by positivity
  have u : (n:ℝ) ≤ (2*(m:ℝ))^72 := by exact_mod_cast hn
  have v := quarter_mono u
  rw [quarter_scale] at v
  have w : c a n ≤ C/(m:ℝ)^90 * exp 4 := by
    apply (b_lower h hj m).trans
    exact mul_le_mul (ha m hm) (exp_le_exp.mpr
      (by linarith only [(le_div_iff₀ mp).mp hd])) (exp_pos _).le (by positivity)
  rw [quarterProfile,one_div,div_inv_eq_mul]
  apply (mul_le_mul w (mul_le_mul u v (by unfold quarter; positivity) (by positivity))
    (by unfold quarter; positivity) (by positivity)).trans_eq
  rw [←pow_add,mul_pow]
  field_simp
  ring

lemma large_slope {m : ℕ} {C : ℝ} (hm : m^72 ≤ n)
    (hc : c a n / powerProfile n ≤ C * (m:ℝ)^18) (h : Moments a) (hn : 1 ≤ n) :
    c a n / quarterProfile n ≤ C := by
  have hp := quarter_pos (by positivity : 0 < (n:ℝ))
  have t : (m:ℝ)^18 ≤ quarter n := by
    rw [←quarter_scale m]
    exact quarter_mono (by exact_mod_cast hm)
  have hC : 0 ≤ C := by
    by_contra! hneg
    exact ((div_pos (c_pos h _) (powerProfile_pos _ hn)).trans_le hc).not_ge
      (mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity))
  have e : c a n / powerProfile n = c a n / quarterProfile n * quarter n := by
    rw [powerProfile,quarterProfile,one_div,one_div,div_inv_eq_mul,div_inv_eq_mul]
    rw [mul_assoc,mul_assoc,←sq,quarter,sq_sqrt (sqrt_nonneg _)]
  rw [e] at hc
  exact (mul_le_mul_iff_left₀ hp).mp (hc.trans (mul_le_mul_of_nonneg_left t hC))

end Tilt
end RandomWalks
