import RandomWalks.FiniteInformation

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

lemma small_log {a t : ℝ} (ha : |a| ≤ 1) (ht : |t| ≤ 1/2) :
    t*a-2*t^2 ≤ log (1+t*a) := by
  have hx : |t*a| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) ha).trans ht
  have hs : 1/2 ≤ 1+t*a := by linarith [(abs_le.mp hx).1]
  have hp : 0 < 1+t*a := by linarith
  have hb := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,←one_div] at hb
  have hu : (t*a)^2 ≤ t^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg t)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have he : 1/(1+t*a) ≤ 1-t*a+2*t^2 := by
    rw [div_le_iff₀ hp]
    linarith only [hu,mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  linarith

omit [Group G] in
lemma bounded_avg {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) : |μ.avg f| ≤ 1 :=
  abs_le.mpr ⟨μ.le_avg (fun x _ => (abs_le.mp (hf x)).1),
    μ.avg_le (fun x _ => (abs_le.mp (hf x)).2)⟩

variable (ν : Law G)

/-- An explicit bound for testing the conditional endpoint against
any real function bounded by one. -/
theorem test_square {x : G} (hx : x ∈ μ.supp) {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    (ν.avg (fun y => f (x*y)) - (μ.prod ν).avg f)^2 ≤ 8 * μ.gain ν x := by
  let t := (ν.avg (fun y => f (x*y)) - (μ.prod ν).avg f)/4
  have ht : |t| ≤ 1/2 := by
    have h₁ := abs_le.mp (ν.bounded_avg (f := fun y => f (x*y)) (fun _ => hf _))
    have h₂ := abs_le.mp ((μ.prod ν).bounded_avg hf)
    unfold t
    rw [abs_le]
    constructor <;> linarith
  have hp (z : G) : 0 < 1+t*f z := by
    have h : |t*f z| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (hf z)).trans ht
    linarith [(abs_le.mp h).1]
  have hg := μ.test_gain ν hx (fun z => 1+t*f z) (fun _ _ => (hp _).le) (fun _ _ => hp _)
  have hl : ν.avg (fun y => t*f (x*y)-2*t^2) ≤
      ν.avg (fun y => log (1+t*f (x*y))) := ν.avg_mono fun _ _ => small_log (hf _) ht
  rw [avg_sub,avg_smul,avg_const] at hl
  rw [avg_add,avg_const,avg_smul] at hg
  unfold t at hl hg
  linarith only [hl,hg]

omit [Group G] in
lemma avg_square (f : G → ℝ) : μ.avg f ^ 2 ≤ μ.avg (fun x => f x ^ 2) := by
  have h : 0 ≤ μ.avg (fun x => (f x - μ.avg f)^2) := μ.le_avg fun _ _ => sq_nonneg _
  simp only [sub_sq,avg_add,avg_sub,avg_mul,avg_smul,avg_const] at h
  linarith

lemma shift {x : G} (hx : x ∈ μ.supp) (f : G → ℝ) :
    (μ.prod ν).avg (fun z => μ.ratio ν x z * f z) = ν.avg (fun y => f (x*y)) := by
  classical
  let S := ν.supp.image (x * ·)
  have hs : S ⊆ (μ.prod ν).supp := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact μ.pair_mem ν hx hy
  have hz (z : G) (_ : z ∈ (μ.prod ν).supp) (hz : z ∉ S) :
      (μ.prod ν).w z * (μ.ratio ν x z * f z) = 0 := by
    have h : x⁻¹*z ∉ ν.supp := fun hy => hz (mem_image.mpr ⟨x⁻¹*z,hy,mul_inv_cancel_left _ _⟩)
    rw [ratio,ν.off _ h,zero_div,zero_mul,mul_zero]
  rw [avg,←sum_subset hs hz]
  unfold S
  rw [sum_image (fun _ _ _ _ he => mul_left_cancel he)]
  refine sum_congr rfl fun y hy => ?_
  rw [←mul_assoc,ratio,inv_mul_cancel_left,
    mul_div_cancel₀ _ ((μ.prod ν).pos _ (μ.pair_mem ν hx hy)).ne']

/-- The total variation distance averaged over the endpoint. -/
def tv := (μ.prod ν).avg (fun z => μ.avg (fun x => |μ.ratio ν x z - 1|))/2

lemma tv_nonneg : 0 ≤ μ.tv ν :=
  div_nonneg ((μ.prod ν).le_avg (fun _ _ => μ.le_avg fun _ _ => abs_nonneg _)) (by norm_num)

lemma distance_sq {x : G} (hx : x ∈ μ.supp) :
    (μ.prod ν).avg (fun z => |μ.ratio ν x z - 1|) ^ 2 ≤ 8 * μ.gain ν x := by
  let f := fun z => if 1 ≤ μ.ratio ν x z then (1:ℝ) else -1
  have hf (z : G) : |f z| ≤ 1 := by unfold f; split <;> norm_num
  have h := μ.test_square ν hx hf
  rw [←μ.shift ν hx,←avg_sub] at h
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => t^2) (avg_congr _ ?_))) h
  intro z _
  unfold f
  split
  next ha => rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring
  next ha => rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp ha).le)]; ring

theorem tv_bound : (μ.tv ν)^2 ≤ 2 * μ.avg (μ.gain ν) := by
  let f := fun x => (μ.prod ν).avg (fun z => |μ.ratio ν x z - 1|)
  have h : μ.avg f ^ 2 ≤ 8*μ.avg (μ.gain ν) := by
    rw [←avg_smul]
    exact (μ.avg_square f).trans (μ.avg_mono fun _ hx => μ.distance_sq ν hx)
  rw [tv,(μ.prod ν).avg_comm μ (fun z x => |μ.ratio ν x z - 1|)]
  unfold f at h
  linarith

end RandomWalks.Law
