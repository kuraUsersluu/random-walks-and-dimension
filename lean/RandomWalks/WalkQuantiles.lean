import RandomWalks.WalkSecond
import Mathlib.Data.Real.Sqrt

open Finset Real Filter
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! The escape of the median needs only unbounded support of the family
of endpoint laws. No diffusive bound is required. -/

variable {G : Type*} [Group G] {μ : Law G} (d : WordLength G)

lemma word_ball_finite (k : ℕ) : ∃ S : Finset G, ∀ x, d.len x ≤ k → x ∈ S := by
  induction k with
  | zero => exact ⟨{1},fun x hx => mem_singleton.mpr ((d.zero x).mp (by omega))⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    let U : Finset G := d.finite.toFinset
    refine ⟨insert 1 ((U ×ˢ T).image (fun p => p.1*p.2)),?_⟩
    intro x hx
    by_cases h : x = 1
    · simp [h]
    obtain ⟨u,v,hu,hv,he⟩ := d.step x h
    have hm : u ∈ U := Set.Finite.mem_toFinset _ |>.mpr hu
    exact mem_insert_of_mem (mem_image.mpr
      ⟨(u,v),mem_product.mpr ⟨hm,hT v (by omega)⟩,he⟩)

lemma far_word [Infinite G] (hg : μ.Generates) (R : ℕ) :
    ∃ m : ℕ, ∃ g ∈ (μ.walk m).supp, 2*R < d.len g := by
  obtain ⟨S,hS⟩ := word_ball_finite d (2*R)
  obtain ⟨g,hg'⟩ := Infinite.exists_notMem_finset S
  obtain ⟨m,hm⟩ := hg g
  exact ⟨m,g,hm,lt_of_not_ge (fun h => hg' (hS _ h))⟩

lemma cross_blocks {R m : ℕ} {g : G} (hg : g ∈ (μ.walk m).supp)
    (hr : 2*R < d.len g) (n : ℕ) (x : G) :
    μ.cross d x n R + (μ.walk m).w g * (1-μ.cross d x n R) ≤
      μ.cross d x (n+m) R := by
  induction n generalizing x with
  | zero =>
    rw [zero_add]
    rcases lt_or_ge R (d.len x) with hx|hx
    · rw [cross_reached _ _ hx,cross_reached _ _ hx]
      simp
    rw [cross_zero _ _ hx,zero_add,sub_zero,mul_one]
    rw [←test (μ.walk m) g,←steps_walk]
    apply avg_mono
    intro l _
    have hl := last_le_max d x l
    have ht := d.mul x⁻¹ (x*l.prod)
    rw [inv_mul_cancel_left,d.inv] at ht
    split_ifs <;> norm_num
    subst g; omega
  | succ n ih =>
    rw [Nat.succ_add]
    rcases lt_or_ge R (d.len x) with hx|hx
    · rw [cross_reached _ _ hx,cross_reached _ _ hx]
      simp
    rw [cross_succ _ _ hx,cross_succ _ _ hx]
    have he := μ.avg_mono (fun y _ => ih (x*y))
    simpa only [avg_add,avg_smul,avg_sub,avg_const] using he

lemma maxMean_unbounded [Infinite G] (hg : μ.Generates) (R : ℕ) :
    ∃ n, (R:ℝ) ≤ μ.maxMean d n := by
  obtain ⟨m,g,hg',hr⟩ := far_word d hg (2*R)
  have hp := (μ.walk m).pos _ hg'
  have hc : ∃ n, 1/2 ≤ μ.cross d 1 n (2*R) := by
    by_contra! h
    have hl (k : ℕ) : (k:ℝ) * ((μ.walk m).w g / 2) ≤ μ.cross d 1 (k*m) (2*R) := by
      induction k with
      | zero => simp only [Nat.cast_zero,zero_mul]; exact μ.cross_nn _ _ _ _
      | succ k ih =>
        rw [Nat.succ_mul,Nat.cast_succ]
        linarith only [ih, cross_blocks d hg' hr (k*m) 1,
          mul_le_mul_of_nonneg_left (h (k*m)).le hp.le]
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ ((μ.walk m).w g / 2))
    have hu := (div_lt_iff₀ (by positivity)).mp hk
    linarith only [hu, hl k,h (k*m)]
  obtain ⟨n,hn⟩ := hc
  refine ⟨n,?_⟩
  have h := μ.cross_markov d n (2*R)
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*(R:ℝ)+1 by positivity)]

variable {d}

theorem Symmetric.ball_eventually_small [Infinite G] (hμ : μ.Symmetric)
    (hg : μ.Generates) (d : WordLength G) (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, μ.ballProb d n r < δ := by
  obtain ⟨b,hb⟩ := (μ.supp.finite_toSet.image d.len).bddAbove
  have hstep : ∀ x ∈ μ.supp, d.len x ≤ b := fun x hx => hb (Set.mem_image_of_mem _ hx)
  obtain ⟨R,hR⟩ := exists_nat_gt ((4*(r:ℝ)+2*b)/δ)
  obtain ⟨n,hn⟩ := maxMean_unbounded d hg R
  have ht := (div_lt_iff₀ hd).mp hR
  filter_upwards [eventually_ge_atTop n] with m hm
  by_contra! h
  linarith only [ht,hμ.ball_maxMean hstep hm r,
    mul_le_mul h hn (Nat.cast_nonneg R) (μ.ballProb_nn d m r)]

def IsMedian (μ : Law G) (d : WordLength G) (n r : ℕ) : Prop :=
  1/2 ≤ μ.ballProb d n r ∧
  1/2 ≤ (μ.walk n).avg (fun x => if r ≤ d.len x then 1 else 0)

lemma median_exists (μ : Law G) (d : WordLength G) (n : ℕ) : ∃ r, μ.IsMedian d n r := by
  obtain ⟨b,hb⟩ := ((μ.walk n).supp.finite_toSet.image d.len).bddAbove
  have he : ∃ r, 1/2 ≤ μ.ballProb d n r := by
    refine ⟨b, le_avg _ ?_⟩
    intro x hx
    have h : d.len x ≤ b := hb (Set.mem_image_of_mem _ hx)
    simp [h]
    norm_num
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  generalize hr : Nat.find he = r
  cases r with
  | zero => simp [avg_const]; norm_num
  | succ r =>
    have h := Nat.find_min he (m := r) (by omega)
    have hc : 1 ≤ μ.ballProb d n r +
        (μ.walk n).avg (fun x => if r+1 ≤ d.len x then 1 else 0) := by
      unfold ballProb
      rw [←avg_add]
      apply le_avg
      intro x _
      split_ifs <;> first | omega | norm_num
    linarith only [h,hc]

/-- At all sufficiently large times, any integer median, the mean and
the root mean square are comparable at that same time. -/
theorem Symmetric.quantiles [Infinite G] (hμ : μ.Symmetric) (hg : μ.Generates)
    (d : WordLength G) :
    ∀ᶠ n in atTop, ∀ r, μ.IsMedian d n r →
       (r:ℝ)/2 ≤ μ.drift d n ∧ μ.drift d n ≤ √(μ.driftSecond d n) ∧
       √(μ.driftSecond d n) ≤ √(μ.maxSecond d n) ∧ √(μ.maxSecond d n) ≤ 18*r := by
  obtain ⟨b,hb⟩ := (μ.supp.finite_toSet.image d.len).bddAbove
  have hstep : ∀ x ∈ μ.supp, d.len x ≤ b := fun x hx => hb (Set.mem_image_of_mem _ hx)
  filter_upwards [hμ.ball_eventually_small hg d b (δ:=1/2) (by norm_num)] with n hn
  intro r hr
  have hbr : b ≤ r := by
    by_contra! h
    exact hn.not_ge (hr.1.trans (μ.ballProb_mono d n h.le))
  have hs := hμ.median_second hstep hr.1 hr.2
  refine ⟨median_lower hr.2,?_,Real.sqrt_le_sqrt hs.2.1,?_⟩
  · exact (Real.le_sqrt (μ.drift_nn d n) ((sq_nonneg _).trans (μ.drift_sq_le d n))).mpr
      (μ.drift_sq_le d n)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,hs.2.2.trans ?_⟩
    calc
      _ ≤ (16*(r:ℝ)+9*r)*(8*(r:ℝ)+4*r) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (r:ℝ)]


end RandomWalks.Law
