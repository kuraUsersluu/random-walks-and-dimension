import RandomWalks.CrossingRestart

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Sum the increments of the square at record times. The one-step
increase is at most B and the expected later increase at most A. -/

variable {G : Type*} [Group G] {μ : Law G} {d : WordLength G}
  {n N B : ℕ}

def maxSecond (μ : Law G) (d : WordLength G) (n : ℕ) :=
  (μ.steps n).avg (fun l => (maxAt d 1 l : ℝ)^2)

def driftSecond (μ : Law G) (d : WordLength G) (n : ℕ) :=
  (μ.walk n).avg (fun y => (d.len y : ℝ)^2)

lemma driftSecond_le_maxSecond (μ : Law G) (d : WordLength G) (n : ℕ) :
    μ.driftSecond d n ≤ μ.maxSecond d n := by
  unfold driftSecond
  rw [←steps_walk]
  apply avg_mono
  intro l _
  have h := last_le_max d 1 l
  rw [one_mul] at h
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

lemma drift_sq_le (μ : Law G) (d : WordLength G) (n : ℕ) :
    μ.drift d n ^ 2 ≤ μ.driftSecond d n := by
  let M := μ.walk n
  let f (y : G) := (d.len y : ℝ)
  have h : 0 ≤ M.avg (fun y => f y ^ 2 - 2*M.avg f*f y + M.avg f ^ 2) :=
    M.le_avg fun y _ => by nlinarith only [sq_nonneg (f y - M.avg f)]
  rw [avg_add,avg_sub,avg_const,avg_smul] at h
  change M.avg f ^ 2 ≤ M.avg (fun y => f y ^ 2)
  linarith only [h]

/-- Excess over a previous record a when the current position is x. -/
def furtherRise (d : WordLength G) (x : G) (a : ℕ) (l : List G) :=
  ((max a (maxAt d x l) - a : ℕ) : ℝ)

lemma rise_mean (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    (hn : n ≤ N) {a : ℕ} {x : G} (hx : d.len x ≤ a) :
    (μ.steps n).avg (furtherRise d x a) ≤ μ.maxMean d N := by
  refine le_trans ?_ (maxMean_mono hb hn)
  apply avg_mono
  intro l _
  have := max_shift d x l
  unfold furtherRise
  exact_mod_cast (show max a (maxAt d x l) - a ≤ maxAt d 1 l by omega)

lemma rise_square (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    (hn : n ≤ N) {a : ℕ} {x : G} (hx : d.len x ≤ a) :
    (μ.steps n).avg (fun l => furtherRise d x a l ^ 2) ≤
       (2*μ.maxMean d N+B)*(μ.steps n).avg (furtherRise d x a) := by
  induction n generalizing x a with
  | zero =>
    have hz : furtherRise d x a [] = 0 := by
      rw [furtherRise,maxAt,max_eq_left hx,Nat.sub_self,Nat.cast_zero]
    simp only [steps_zero,hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
  | succ n ih =>
    rw [steps_succ,steps_succ,←avg_smul]
    apply avg_mono
    intro y hy
    let z := x*y
    let b := max a (d.len z)
    let u : ℝ := ((b-a : ℕ):ℝ)
    have hz : d.len z ≤ b := le_max_right _ _
    have hu : 0 ≤ u := by unfold u; positivity
    have hu' : u ≤ (B:ℝ) := by
      have : d.len z ≤ a+B := (d.mul x y).trans (Nat.add_le_add hx (hb y hy))
      unfold u
      exact_mod_cast (show b-a ≤ B by unfold b; omega)
    have e (l : List G) : furtherRise d x a (y::l) = u + furtherRise d z b l := by
      unfold furtherRise u
      rw [maxAt,←Nat.cast_add]
      have := start_le_max d z l
      change ((max a (max (d.len x) (maxAt d z l)) - a : ℕ):ℝ) = _
      apply congrArg (fun m : ℕ => (m:ℝ))
      unfold b
      omega
    have e' (l : List G) : furtherRise d x a (y::l)^2 =
        u^2 + 2*u*furtherRise d z b l + furtherRise d z b l^2 := by
      rw [e]; ring
    simp only [e',avg_add,avg_const,avg_smul]
    simp only [e,avg_add,avg_const]
    have hn' : n ≤ N := by omega
    linarith only [ih hn' hz, mul_le_mul_of_nonneg_left hu' hu,
      mul_le_mul_of_nonneg_left (rise_mean hb hn' hz) hu]

theorem maxSecond_le (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (n : ℕ) :
    μ.maxSecond d n ≤ (2*μ.maxMean d n+B)*μ.maxMean d n := by
  have h := rise_square hb (le_refl n) (show d.len 1 ≤ 0 by rw [d.at_one])
  have e : furtherRise d 1 0 = (fun l => (maxAt d 1 l : ℝ)) := by
    funext l
    simp [furtherRise]
  rw [e] at h
  exact h

theorem Symmetric.median_second (hμ : μ.Symmetric) (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    {r : ℕ} (hlo : 1/2 ≤ μ.ballProb d n r) (hhi : 1/2 ≤ (μ.walk n).avg
    (fun x => if r ≤ d.len x then 1 else 0)) :
    ((r:ℝ)/2)^2 ≤ μ.driftSecond d n ∧
      μ.driftSecond d n ≤ μ.maxSecond d n ∧
      μ.maxSecond d n ≤ (16*(r:ℝ)+9*B)*(8*(r:ℝ)+4*B) := by
  obtain ⟨hl,_,hu⟩ := hμ.median_bounds hb hlo hhi
  refine ⟨(pow_le_pow_left₀ (by positivity) hl _).trans (μ.drift_sq_le d n),
    μ.driftSecond_le_maxSecond d n, (maxSecond_le hb n).trans ?_⟩
  exact mul_le_mul (by linarith only [hu]) hu (μ.maxMean_nn d n) (by positivity)


end RandomWalks.Law
