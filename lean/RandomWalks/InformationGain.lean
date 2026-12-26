import RandomWalks.BlockGrouping

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

variable (ν η : Law G)

omit [Group G] in
lemma avg_comm (f : G → G → ℝ) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Density of the endpoint conditional on first factor x, relative
to the unconditional endpoint law. -/
def ratio (x z : G) := ν.w (x⁻¹*z)/(μ.prod ν).w z

lemma ratio_nonneg (x z : G) : 0 ≤ μ.ratio ν x z :=
  div_nonneg (ν.nonneg _) ((μ.prod ν).nonneg _)

lemma ratio_pos {x y : G} (hx : x ∈ μ.supp) (hy : y ∈ ν.supp) :
    0 < μ.ratio ν x (x*y) := by
  rw [ratio,inv_mul_cancel_left]
  exact div_pos (ν.pos _ hy) ((μ.prod ν).pos _ (μ.pair_mem ν hx hy))

lemma ratio_avg (x : G) : (μ.prod ν).avg (μ.ratio ν x) ≤ 1 := by
  classical
  let S := (μ.prod ν).supp
  let f : G → G := fun z => x⁻¹*z
  have he : ∀ z ∈ S, (μ.prod ν).w z * μ.ratio ν x z = ν.w (f z) := by
    intro z hz
    rw [ratio,mul_div_cancel₀ _ ((μ.prod ν).pos _ hz).ne']
  rw [avg,sum_congr (rfl : S = S) he]
  have h := ν.weigh (S.image f)
  rwa [sum_image (fun _ _ _ _ h => mul_left_cancel h)] at h

lemma log_ratio {x : G} (hx : x ∈ μ.supp) :
    ν.avg (fun y => log (μ.ratio ν x (x*y))) = μ.gain ν x := by
  refine ν.avg_congr fun y hy => ?_
  rw [ratio,inv_mul_cancel_left,log_div (ν.pos _ hy).ne'
    ((μ.prod ν).pos _ (μ.pair_mem ν hx hy)).ne']
  unfold info
  ring

/-- Adding independent increments can only decrease the relative
entropy associated with a fixed first factor. -/
theorem gain_data {x : G} (hx : x ∈ μ.supp) :
    μ.gain (ν.prod η) x ≤ μ.gain ν x := by
  let f := μ.ratio (ν.prod η) x
  have h : η.avg (fun z => ν.avg (fun y => log (f (x*y*z))) + 1 -
      (μ.prod ν).avg (fun g => f (g*z))) ≤ μ.gain ν x := by
    refine η.avg_le fun z hz =>
      μ.test_gain ν hx (fun g => f (g*z)) (fun _ _ => μ.ratio_nonneg _ _ _) ?_
    intro y hy
    change 0 < f (x*y*z)
    rw [mul_assoc]
    exact μ.ratio_pos _ hx (ν.pair_mem η hy hz)
  rw [avg_sub,avg_add,avg_const,
    η.avg_comm ν (fun z y => log (f (x*y*z))),
    η.avg_comm (μ.prod ν) (fun z g => f (g*z)),
    ←prod_avg,prod_assoc] at h
  rw [←μ.log_ratio _ hx,prod_avg]
  have hn : (μ.prod (ν.prod η)).avg f ≤ 1 := μ.ratio_avg _ x
  simp only [mul_assoc] at h
  unfold f at h hn
  linarith

/-- The index n counts the increments after the first. -/
def mutualInfo (n : ℕ) := μ.avg (μ.gain (μ.walk n))

lemma mutual_nonneg (n : ℕ) : 0 ≤ μ.mutualInfo n :=
  μ.le_avg fun _ hx => μ.gain_nonneg _ hx

theorem mutual_eq (n : ℕ) :
    μ.mutualInfo n = (μ.walk (n+1)).entropy - (μ.walk n).entropy := by
  rw [walk,entropy_diff]
  rfl

theorem mutual_anti : Antitone μ.mutualInfo := by
  apply antitone_nat_of_succ_le
  intro n
  unfold mutualInfo
  rw [blocks]
  exact μ.avg_mono fun _ hx => μ.gain_data _ _ hx

theorem information_sum (n : ℕ) :
    ∑ i ∈ range n, μ.mutualInfo i = (μ.walk n).entropy := by
  induction n with
  | zero => simp [μ.entropy_zero]
  | succ n ih => rw [sum_range_succ,ih,mutual_eq]; ring

theorem mutual_rate {n : ℕ} (hn : 1 ≤ n) : μ.mutualInfo (n-1) ≤ μ.rate n := by
  rw [rate,le_div_iff₀ (by positivity),←information_sum]
  have h := sum_le_sum (s := range n) (f := fun _ => μ.mutualInfo (n-1)) (g := μ.mutualInfo)
    (fun i hi => μ.mutual_anti (by have := mem_range.mp hi; omega))
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm] using h

theorem rate_anti : AntitoneOn μ.rate (Set.Ici 1) := by
  intro m hm n hn0 hmn
  clear hn0
  change 1 ≤ m at hm
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hn := hm.trans hmn
    have hp : μ.mutualInfo n ≤ μ.rate n :=
      (μ.mutual_anti (Nat.sub_le _ _)).trans (μ.mutual_rate hn)
    apply le_trans _ ih
    rw [mutual_eq,rate,le_div_iff₀ (by positivity)] at hp
    rw [rate, rate, Nat.cast_succ,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end RandomWalks.Law
