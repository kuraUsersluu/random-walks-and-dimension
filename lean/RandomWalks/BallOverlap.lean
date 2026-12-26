import RandomWalks.LawTensor

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! A two-sided estimate for independent samples close in word distance.
The two samples may have different laws. -/

variable {G : Type*} [Group G] (μ ν : Law G) (d : WordLength G)

def ballProb (n r : ℕ) : ℝ :=
  (μ.walk n).avg (fun x => if d.len x ≤ r then 1 else 0)

lemma ballProb_nn (n r : ℕ) : 0 ≤ μ.ballProb d n r :=
  le_avg _ (by intro x _; split <;> simp)

lemma ballProb_le (n r : ℕ) : μ.ballProb d n r ≤ 1 :=
  avg_le _ (by intro x _; split <;> simp)

lemma ballProb_mono (n : ℕ) {r s : ℕ} (h : r ≤ s) :
    μ.ballProb d n r ≤ μ.ballProb d n s := by
  apply avg_mono
  intro x _
  dsimp
  split_ifs <;> first | omega | norm_num

/-- Mass of a ball around a specified point. -/
def ballAt (r : ℕ) (x : G) :=
  μ.avg (fun y => if d.len (x⁻¹*y) ≤ r then 1 else 0)

lemma ballAt_nn (r : ℕ) (x : G) : 0 ≤ μ.ballAt d r x :=
  le_avg _ (by intro y _; split <;> simp)

lemma ballAt_pos {x y : G} {r : ℕ} (hy : y ∈ μ.supp)
    (h : d.len (x⁻¹*y) ≤ r) : 0 < μ.ballAt d r x := by
  refine lt_of_lt_of_le ?_ (μ.weight_le
    (f := fun z => if d.len (x⁻¹*z) ≤ r then 1 else 0)
    (fun _ _ => by dsimp; split <;> simp) hy)
  simp [h,μ.pos y hy]

lemma ballReverse (x y : G) : d.len (y⁻¹*x) = d.len (x⁻¹*y) := by
  simpa only [mul_inv_rev,inv_inv] using d.inv (x⁻¹*y)

lemma ballAt_compare {x y : G} {r : ℕ} (h : d.len (x⁻¹*y) ≤ r) :
    μ.ballAt d r x ≤ μ.ballAt d (2*r) y := by
  apply avg_mono
  intro z _
  dsimp
  have ht := d.mul (y⁻¹*x) (x⁻¹*z)
  rw [mul_assoc,mul_inv_cancel_left,ballReverse d x y] at ht
  split_ifs <;> first | omega | norm_num

def ballRatio (r : ℕ) (x y : G) : ℝ :=
  if d.len (x⁻¹*y) ≤ r then ν.ballAt d r x / μ.ballAt d r y else 0

lemma ballRatio_avg (r : ℕ) : μ.avg (fun x => ν.avg (ballRatio μ ν d r x)) ≤
    ν.avg (ν.ballAt d (2*r)) := by
  rw [avg_exchange]
  apply avg_mono
  intro y _
  calc
    _ ≤ μ.avg (fun x =>
          (if d.len (y⁻¹*x) ≤ r then 1 else 0) *
          (ν.ballAt d (2*r) y / μ.ballAt d r y)) := by
      apply avg_mono
      intro x _
      dsimp only [ballRatio]
      rw [ballReverse d x y]
      split
      · rename_i h
        rw [one_mul]
        exact div_le_div_of_nonneg_right (ν.ballAt_compare d h) (μ.ballAt_nn d r y)
      · simp
    _ = μ.ballAt d r y * (ν.ballAt d (2*r) y / μ.ballAt d r y) := avg_mul _ _ _
    _ ≤ _ := by
      rcases (μ.ballAt_nn d r y).eq_or_lt with h|h
      · rw [←h,zero_mul]
        exact ν.ballAt_nn d _ _
      · rw [mul_comm,div_mul_cancel₀ _ h.ne']

lemma ballQuadratic (r : ℕ) (t : ℝ) :
    2*t * μ.avg (ν.ballAt d r) ≤
       t^2 * ν.avg (ν.ballAt d (2*r)) + μ.avg (μ.ballAt d (2*r)) := by
  calc
    _ ≤ t^2 * μ.avg (fun x => ν.avg (ballRatio μ ν d r x)) +
          ν.avg (fun y => μ.avg (ballRatio ν μ d r y)) := by
      rw [avg_exchange ν μ (ballRatio ν μ d r), ←avg_smul, ←avg_smul, ←avg_add]
      apply avg_mono
      intro x hx
      dsimp only [ballAt]
      rw [← avg_smul, ← avg_smul, ← avg_add]
      apply avg_mono
      intro y hy
      dsimp only [ballRatio]
      rw [ballReverse d x y]
      split
      · rename_i h
        have hu := ν.ballAt_pos d hy h
        have hv := μ.ballAt_pos d hx ((ballReverse d x y).le.trans h)
        field_simp
        nlinarith only [sq_nonneg (t * ν.ballAt d r x - μ.ballAt d r y)]
      · simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (μ.ballRatio_avg ν d r) (sq_nonneg _))
      (ν.ballRatio_avg μ d r)

/-- Close pairs across two laws are controlled by close pairs within each law. -/
theorem ball_overlap (r : ℕ) :
    μ.avg (ν.ballAt d r) ^ 2 ≤
      ν.avg (ν.ballAt d (2*r)) * μ.avg (μ.ballAt d (2*r)) := by
  let p := μ.avg (ν.ballAt d r)
  let a := ν.avg (ν.ballAt d (2*r))
  let b := μ.avg (μ.ballAt d (2*r))
  have h (t : ℝ) : 2*t*p ≤ t^2*a+b := μ.ballQuadratic ν d r t
  have ha : 0 ≤ a := ν.le_avg fun _ _ => ν.ballAt_nn d _ _
  change p^2 ≤ a*b
  rcases ha.eq_or_lt with he|hp
  · rw [←he,zero_mul]
    by_cases hz : p = 0
    · simp [hz]
    have hc := h ((b+1)/(2*p))
    rw [←he,mul_zero,zero_add,mul_right_comm, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hz)] at hc
    linarith
  · have hc := h (p/a)
    field_simp at hc
    nlinarith

variable {μ} (hμ : μ.Symmetric)
include hμ

lemma Symmetric.blocks_ball (i j r : ℕ) :
    μ.ballProb d (i+j) r = (μ.walk i).avg ((μ.walk j).ballAt d r) := by
  rw [ballProb,blocks,prod_avg,←(hμ.walk_symm i).avg_inv]
  rfl

omit hμ in
lemma ballAt_translate (M : Law G) (y x : G) (r : ℕ) :
    (M.image (fun z => y*z)).ballAt d r (y*x) = M.ballAt d r x := by
  simp only [ballAt,image_avg,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

omit hμ in
lemma ball_at_translate_le (M : Law G) (y : G) (r : ℕ) :
    M.avg ((M.image (fun z => y*z)).ballAt d r) ≤ M.avg (M.ballAt d (2*r)) := by
  have h := ball_overlap M (M.image (fun z => y*z)) d r
  rw [image_avg] at h
  simp only [ballAt_translate] at h
  have hnn : 0 ≤ M.avg (M.ballAt d (2*r)) := M.le_avg fun _ _ => M.ballAt_nn d _ _
  nlinarith

/-- Split the path into independent end pieces of length k and a middle
piece of length u. Conditional on its product y the end samples have
laws M and yM, so both factors in the close-pairs bound agree. -/
theorem Symmetric.even_ball (k u r : ℕ) :
    μ.ballProb d (k+(u+k)) r ≤ μ.ballProb d (2*k) (2*r) := by
  rw [hμ.blocks_ball,blocks μ u k,two_mul k,hμ.blocks_ball]
  unfold ballAt
  simp only [prod_avg]
  rw [avg_exchange]
  apply avg_le
  intro y _
  have h := ball_at_translate_le d (μ.walk k) y r
  unfold ballAt at h
  simpa only [image_avg] using h

omit hμ in
lemma ball_extra_step {B : ℕ} (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (n r : ℕ) :
    μ.ballProb d n r ≤ μ.ballProb d (n+1) (r+B) := by
  rw [ballProb,ballProb,blocks,walk_one,prod_avg]
  apply avg_mono
  intro x _
  apply le_avg
  intro y hy
  have := hb y hy
  have := d.mul x y
  split_ifs <;> first | omega | norm_num

/-- At every earlier time a slightly enlarged ball has at least
the probability originally observed. -/
theorem Symmetric.ballEarlier {B : ℕ} (hb : ∀ x ∈ μ.supp, d.len x ≤ B)
    {j n : ℕ} (hj : j ≤ n) (r : ℕ) :
    μ.ballProb d n r ≤ μ.ballProb d j (2*r+B) := by
  let k := j/2
  have hk : k+k ≤ n := by unfold k; omega
  have h := hμ.even_ball d k (n-2*k) r
  rw [show k+(n-2*k+k) = n by omega] at h
  refine h.trans ?_
  rcases show j = 2*k ∨ j = 2*k+1 by unfold k; omega with he|he
  · rw [he]
    exact μ.ballProb_mono d _ (Nat.le_add_right _ _)
  · rw [he]
    exact ball_extra_step d hb _ _

end RandomWalks.Law
