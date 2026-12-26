import RandomWalks.WeightedDeparture

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted

variable {V : Type*} (G : Weighted V) (o : V) {v : ℝ}

/-- If d n counts departures through time n−1, the arrivals through
time n have density f+P(d n) by reversibility. -/
def stopped (d : ℕ → V → ℝ) (n : ℕ) (x : V) :=
  G.source o x + G.P (d n) x - d (n+1) x

/-- Deterministic description of a randomized stop by its cumulative
flows. Monotonicity of both sequences says the incoming mass at each
time is split into nonnegative stopping and departing masses. -/
structure Admissible (v : ℝ) (d : ℕ → V → ℝ) : Prop where
  initial : ∀ x, d 0 x = 0
  depart : ∀ x, Monotone (fun n => d n x)
  nonneg : ∀ n x, 0 ≤ G.stopped o d n x
  stop : ∀ x, Monotone (fun n => G.stopped o d n x)
  cap : ∀ n x, G.stopped o d n x ≤ 1/v

lemma fill_stop (v : ℝ) (n : ℕ) (x : V) :
    G.stopped o (G.fill o v) n x = min (1/v) (G.source o x + G.P (G.fill o v n) x) := by
  rw [stopped,fill]
  generalize G.source o x + G.P (G.fill o v n) x = a
  rcases le_total a (1/v) with ht|ht
  · rw [max_eq_left (sub_nonpos.mpr ht),min_eq_right ht,sub_zero]
  · rw [max_eq_right (sub_nonneg.mpr ht),min_eq_left ht]
    ring

theorem admissible (hv : 0 < v) : G.Admissible o v (G.fill o v) where
  initial := by simp [fill]
  depart := G.fill_mono o v
  nonneg n x := by
    rw [G.fill_stop]
    exact le_min (by positivity) (add_nonneg (G.source_nonneg _ _)
      (G.P_nonneg (G.fill_nonneg o v n) x))
  stop x := by
    intro n m h
    simp only [G.fill_stop]
    exact min_le_min le_rfl (add_le_add le_rfl (G.P_mono (fun y => G.fill_mono o v y h) x))
  cap := G.fill_cap o v

theorem earliest {d : ℕ → V → ℝ} (hd : G.Admissible o v d) (n : ℕ) (x : V) :
    G.fill o v n x ≤ d n x := by
  induction n generalizing x with
  | zero => rw [fill,hd.initial]
  | succ n ih =>
    rw [fill]
    have h := hd.cap n x
    unfold stopped at h
    have hi : d 0 x ≤ d (n+1) x := hd.depart x (Nat.zero_le _)
    rw [hd.initial] at hi
    exact max_le hi (by linarith only [h,G.P_mono ih x])

variable (h : G.Escapes)
include h

theorem stopped_limit (hv : 0 < v) (x : V) :
    Tendsto (fun n => G.stopped o (G.fill o v) n x) atTop (𝓝 (G.terminal o v x)) :=
  ((G.P_lim (G.limit o h hv) x).const_add (G.source o x)).sub
    ((G.limit o h hv x).comp (tendsto_add_atTop_nat 1))

theorem terminal_mass (hv : 0 < v) :
    HasSum (fun x => G.m x*G.terminal o v x) 1 := by
  classical
  obtain ⟨S,_,hS⟩ := G.domain o h hv
  have hz (x : V) (hx : x ∉ S) : G.u o v x = 0 :=
    le_antisymm (le_of_not_gt (mt (hS x).mpr hx)) (G.u_nonneg o h hv _)
  have hcol (y : V) :
      HasSum (fun x => G.m x * G.p x y * G.u o v y) (G.m y * G.u o v y) := by
    simp_rw [fun x => G.balance x y]
    have ht : HasSum (G.p y) 1 := by
      rw [←G.stochastic y]
      exact hasSum_sum_of_ne_finset_zero (G.off y)
    simpa using (ht.mul_left (G.m y)).mul_right (G.u o v y)
  have he : HasSum (fun x => G.m x * G.P (G.u o v) x) (G.cost o v) := by
    have ht := hasSum_sum (s := S) (fun y _ => hcol y)
    rw [cost,tsum_eq_sum (s := S) (fun y hy => by rw [hz y hy,mul_zero])]
    simp_rw [fun x => G.restrict_sum S (G.u o v) x (fun y _ => hz y),mul_sum,←mul_assoc]
    exact ht
  have hf : HasSum (fun x => G.m x*G.source o x) 1 := by
    convert (hasSum_ite_eq o (1:ℝ)) using 1
    ext x
    simp only [source]
    by_cases hx : x = o
    · simp [hx,(G.mpos o).ne']
    · simp [hx]
  simpa only [terminal,mul_sub,mul_add,add_sub_cancel_right] using
    (hf.add he).sub (G.cost_sum o h hv)

/-- The uniform upper bounds on expected time are tested by the
nonnegative partial sums of the cumulative departures. -/
def feasible (v : ℝ) : Set ℝ :=
  {C | ∃ d, G.Admissible o v d ∧ ∀ n (S : Finset V), ∑ x ∈ S, G.m x*d n x ≤ C}

theorem optimal (hv : 0 < v) : IsLeast (G.feasible o v) (G.cost o v) := by
  have ht := G.cost_sum o h hv
  constructor
  · refine ⟨G.fill o v,G.admissible o hv,?_⟩
    intro n S
    refine le_trans ?_ ((ht.summable.sum_le_tsum S (fun x _ =>
      mul_nonneg (G.mpos x).le (G.u_nonneg o h hv x))).trans_eq ht.tsum_eq)
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (le_ciSup (G.fill_bounded o h hv x) n) (G.mpos x).le
  · rintro C ⟨d,hd,hC⟩
    apply le_of_tendsto ht
    refine Eventually.of_forall fun S => ?_
    have he : Tendsto (fun n => ∑ x ∈ S, G.m x*G.fill o v n x) atTop
        (𝓝 (∑ x ∈ S, G.m x*G.u o v x)) :=
      tendsto_finset_sum S (fun x _ => (G.limit o h hv x).const_mul _)
    apply le_of_tendsto he
    exact Eventually.of_forall fun n => (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (G.earliest o hd n x) (G.mpos x).le).trans (hC n S)

end RandomWalks.Weighted
