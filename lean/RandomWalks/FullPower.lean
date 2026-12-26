import RandomWalks.FullWalk
import RandomWalks.TiltColumn

open Filter Finset Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks

/-! Two ways to supply the summable midpoint hypothesis. A record
estimate for tilted moments suffices for any spectral radius. Below
norm one the unconditional power theorem also gives a direct test on
the denominator of a midpoint probability. -/

def powerProfile (n : ℕ) : ℝ := 1 / ((n:ℝ) * √n)

theorem powerProfile_pos (n : ℕ) (hn : 1 ≤ n) : 0 < powerProfile n := by
  unfold powerProfile
  positivity

lemma powerProfile_step (n : ℕ) (hn : 1 ≤ n) :
    powerProfile n ≤ 4 / √n - 4 / √((n:ℝ)+1) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have t : (1:ℝ) ≤ n := by exact_mod_cast hn
  have x := sq_sqrt np.le
  have y := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have u := sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
  have z := mul_le_mul_of_nonneg_right u (sqrt_nonneg ((n:ℝ)+1))
  unfold powerProfile
  field_simp
  apply (mul_le_mul_iff_right₀ (show 0 < √(n:ℝ)+√((n:ℝ)+1) by positivity)).mp
  linarith only [z,t,y,congrArg (fun v => (n:ℝ)*v) x,congrArg (fun v => (n:ℝ)*v) y]

theorem summable_powerProfile : Summable powerProfile := by
  apply (summable_nat_add_iff 1).mp
  have u (m : ℕ) :
      (∑ i ∈ range m, powerProfile (i+1)) ≤ 4 - 4 / √((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have t := powerProfile_step (m+1) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at t
      rw [sum_range_succ,Nat.cast_succ]
      linarith only [ih,t]
  exact summable_of_sum_range_le (fun n => (powerProfile_pos _ (by omega)).le)
    (fun n => (u n).trans (sub_le_self _ (by positivity)))

/-- Records are required only for positive indices. -/
theorem summable_of_tilt_records {a g : Seq} (ha : Tilt.Moments a)
    (hg : ∀ n, 1 ≤ n → 0 < g n) (hs : Summable g) {C : ℝ}
    (hr : ∀ n, Tilt.Record a g n → Tilt.c a n / g n ≤ C) :
    Summable (fun i => a i ^ 2 / a (2*i)) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le
    (fun i => div_nonneg (sq_nonneg _) (ha.pos _).le)
    ?_ (((summable_nat_add_iff 1).mpr hs).mul_left C)
  intro i
  exact (Tilt.midpoint ha _).2.trans ((div_le_iff₀ (hg _ (by omega))).mp
    (Tilt.bounded_iff_records.mpr hr _ (by omega)))

namespace Counting
namespace Kernel
open L2
variable {V : Type*} (K : Kernel V) (o : V)
    (hr : ∀ x, ∑' y, K.q x y = 1)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧ ∀ y z, K.q (g y) (g z) = K.q y z)

def evenNormalized (i : ℕ) : ℝ := K.power (2*i) o o / ‖K.op‖^(2*i)

include hr htr

theorem normalized_moments : Tilt.Moments (K.evenNormalized o) := by
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have ht : HilbertKernel.Transitive delta K.op o := by
    simpa only [HilbertKernel.Transitive, K.entry_eq] using htr
  have t := (HilbertKernel.normalized_even (orthonormal V) expansion K.symmetric ht
    (HilbertKernel.norm_pos hu o)).1
  unfold evenNormalized
  simpa only [power_eq] using t

omit htr in
theorem normalized_midpoint (i : ℕ) :
    K.power (2*i) o o ^2 / K.power (4*i) o o =
      K.evenNormalized o i ^2 / K.evenNormalized o (2*i) := by
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have t := congrFun (midpoint_weight (inv_pos.mpr (HilbertKernel.norm_pos hu o))
    (fun n => K.power n o o)) i
  simpa only [midpoint, reweight, evenNormalized, inv_pow, div_eq_mul_inv,
    show 2*(2*i) = 4*i by omega] using t.symm

theorem limit_of_tilt_records {g : Seq} (hg : ∀ n, 1 ≤ n → 0 < g n)
    (hs : Summable g) {C : ℝ}
    (h : ∀ n, Tilt.Record (K.evenNormalized o) g n → Tilt.c (K.evenNormalized o) n / g n ≤ C) :
    SmallMiddle (fun n => K.power n o o) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  have t : Summable (midpoint (fun n => K.power n o o)) := by
    have eq : midpoint (fun n => K.power n o o) =
        fun i => K.evenNormalized o i ^2 / K.evenNormalized o (2*i) :=
      funext (K.normalized_midpoint o hr)
    rw [eq]
    exact summable_of_tilt_records (K.normalized_moments o hr htr) hg hs h
  exact ((K.full_criterion hr o htr).2 t).2

theorem limit_of_tilt_power {C : ℝ}
    (h : ∀ n, Tilt.Record (K.evenNormalized o) powerProfile n →
      (n:ℝ)*√n*Tilt.c (K.evenNormalized o) n ≤ C) :
    SmallMiddle (fun n => K.power n o o) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  apply K.limit_of_tilt_records o hr htr powerProfile_pos summable_powerProfile (C := C)
  intro n hn
  rw [powerProfile,one_div,div_inv_eq_mul,mul_comm]
  exact h n hn

/-- A separate test using the unconditional power theorem. Below
norm one a summable reciprocal of n³ times the normalized return at
4n is sufficient, with no assumption on the numerator. -/
theorem limit_of_denominator (hρ : ‖K.op‖ < 1)
    (hs : Summable (fun i : ℕ => 1 / ((i:ℝ)^3 * K.evenNormalized o (2*i)))) :
    SmallMiddle (fun n => K.power n o o) ∧
    Tendsto (fun n => K.first o n / K.power n o o)
      (atTop ⊓ principal {n | 0 < K.power n o o})
      (𝓝 ((1 / ∑' n, K.power n o o / ‖K.op‖^n)^2)) := by
  obtain ⟨D,hD,hd⟩ := K.return_bound hr o htr hρ
  have hu (x : V) : HasSum (HilbertKernel.entry delta K.op x) 1 := by
    rw [show HilbertKernel.entry delta K.op x = K.q x from funext (K.entry_eq x)]
    exact (K.rows x).hasSum_iff.mpr (hr x)
  have hp := HilbertKernel.norm_pos hu o
  have hm := K.normalized_moments o hr htr
  suffices t : Summable (midpoint (fun n => K.power n o o)) from
    ((K.full_criterion hr o htr).2 t).2
  have eq : midpoint (fun n => K.power n o o) =
      fun i => K.evenNormalized o i ^2 / K.evenNormalized o (2*i) :=
    funext (K.normalized_midpoint o hr)
  rw [eq]
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => div_nonneg (sq_nonneg _) (hm.pos _).le)
    ?_ (((summable_nat_add_iff 1).mpr hs).mul_left (D^2))
  intro k
  let i := k+1
  have ip : 0 < (i:ℝ) := by unfold i; positivity
  have t : K.evenNormalized o i ≤ D / ((i:ℝ)*√i) := by
    have b := hd (2*i) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at b
    rw [evenNormalized,div_le_iff₀ (pow_pos hp _),div_mul_eq_mul_div]
    apply b.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (by linarith) (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _) (by positivity))
  have a := pow_le_pow_left₀ (hm.pos i).le t 2
  rw [div_pow,mul_pow,sq_sqrt ip.le,show (i:ℝ)^2*i = (i:ℝ)^3 by ring] at a
  change K.evenNormalized o i ^2 / K.evenNormalized o (2*i) ≤
    D^2 * (1 / ((i:ℝ)^3 * K.evenNormalized o (2*i)))
  rw [← div_eq_mul_one_div]
  exact (div_le_div_of_nonneg_right a (hm.pos (2*i)).le).trans_eq (by ring)

end Kernel

namespace RegularGraph
variable {V : Type*} (G : RegularGraph V)

theorem limit_of_denominator (o : V)
    (htr : ∀ x, ∃ g : Equiv.Perm V, g o = x ∧
      ∀ y z, g z ∈ G.nbr (g y) ↔ z ∈ G.nbr y)
    (hρ : G.rho < 1)
    (hs : Summable (fun i : ℕ => G.rho^(4*i) / ((i:ℝ)^3 * G.prob (4*i) o o))) :
    SmallMiddle (fun n => G.prob n o o) ∧
    Tendsto (fun n => G.first o n / G.prob n o o)
      (atTop ⊓ principal {n | 0 < G.prob n o o})
      (𝓝 ((1 / ∑' n, G.prob n o o / G.rho^n)^2)) := by
  simp only [prob_eq,first_eq,rho] at hs ⊢
  apply G.walk.limit_of_denominator o (fun x => (G.stochastic x).tsum_eq)
    (G.walk_transitive o htr) hρ
  have t (i : ℕ) : 1 / ((i:ℝ)^3 * G.walk.evenNormalized o (2*i)) =
      ‖G.walk.op‖^(4*i) / ((i:ℝ)^3 * G.walk.power (4*i) o o) := by
    rw [Kernel.evenNormalized,show 2*(2*i) = 4*i by omega,←mul_div_assoc,
      div_div_eq_mul_div,one_mul]
  simp_rw [t]
  exact hs

end RegularGraph
end Counting
end RandomWalks
