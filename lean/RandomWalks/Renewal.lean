import RandomWalks.Convolution

open Filter Finset
open scoped BigOperators Topology
noncomputable section

namespace RandomWalks

/-!
The renewal equation of *First returns and Green sums* in a scalar clock.
The input is the usual first-visit decomposition on integer times.
Time zero contributes to ordinary visits but never to first returns.
-/

/-- The hypothesis on a pair of renewal sequences. No irreducibility,
reversibility or summability is used in the coefficient identities. -/
structure Renewal (p f : Seq) : Prop where
  p_nonneg : ∀ i, 0 ≤ p i
  f_nonneg : ∀ i, 0 ≤ f i
  f_zero : f 0 = 0
  equation : p = unitMass + conv f p

def survival (f : Seq) : Seq := fun n => 1 - cumul f n

namespace Renewal
variable {p f : Seq} (h : Renewal p f)
include h

theorem initial : p 0 = 1 := by
  have e := congrFun h.equation 0
  simpa [conv, unitMass, h.f_zero] using e

theorem green_ge_one (n : ℕ) : 1 ≤ cumul p n := by
  have t := cumul_mono h.p_nonneg (Nat.zero_le n)
  simpa [show cumul p 0 = 1 by simp [cumul, h.initial]] using t

theorem coeff (n : ℕ) (hn : n ≠ 0) : conv f p n = p n := by
  simpa [unitMass, hn] using (congrFun h.equation n).symm

theorem inverse : conv p (unitMass - f) = unitMass := by
  rw [conv_sub, conv_unitMass, conv_comm p f, sub_eq_iff_eq_add]
  exact h.equation

theorem last_visit : conv p (survival f) = fun _ => 1 := by
  have e : survival f = conv (unitMass - f) (fun _ => 1) := by
    rw [sub_conv, unitMass_conv, conv_ones]
    rfl
  rw [e, ← conv_assoc, h.inverse, unitMass_conv]

theorem derivative : weighted p = conv (conv p p) (weighted f) := by
  have e := congrArg weighted h.equation
  rw [weighted_add, weighted_unitMass, zero_add, weighted_conv] at e
  have d : conv (unitMass - f) (weighted p) = conv (weighted f) p := by
    rw [sub_conv, unitMass_conv, sub_eq_iff_eq_add]
    exact e
  have t := congrArg (conv p) d
  rw [← conv_assoc, h.inverse, unitMass_conv, conv_comm (weighted f) p,
    ← conv_assoc] at t
  exact t

theorem cumulative (n : ℕ) : cumul p n = 1 + cumul (conv f p) n := by
  have e := congrArg (fun a => cumul a n) h.equation
  simpa [cumul, unitMass, sum_add_distrib] using e

/-- Both a finite-time escape bound and a one-sided Green estimate. -/
theorem escape_bound (n : ℕ) : cumul p n * survival f n ≤ 1 := by
  have e := (conv_sandwich h.f_nonneg h.p_nonneg n).1
  unfold survival
  linarith [h.cumulative n]

/-- The square of side n lies in the triangle of side 2n. -/
theorem mass_bound (n : ℕ) : cumul f n * cumul p n ≤ cumul p (n + n) - 1 := by
  linarith [(conv_sandwich h.f_nonneg h.p_nonneg n).2, h.cumulative (n+n)]

/-- The potential at the root times the probability of escape is one. -/
theorem green_identity {q G : ℝ} (hf : HasSum f q) (hp : HasSum p G) :
    G * (1 - q) = 1 := by
  have tp := cumul_limit hp
  have tf := cumul_limit hf
  have up : G * (1 - q) ≤ 1 :=
    le_of_tendsto (tp.mul (tendsto_const_nhds.sub tf)) (Eventually.of_forall h.escape_bound)
  have ta : Tendsto (fun n : ℕ => n + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have lo : q * G ≤ G - 1 :=
    le_of_tendsto_of_tendsto (tf.mul tp) ((tp.comp ta).sub tendsto_const_nhds)
      (Eventually.of_forall h.mass_bound)
  linarith

theorem summable_of_escape {q : ℝ} (hf : HasSum f q) (hq : q < 1) : Summable p := by
  by_contra hdiv
  have lim : Tendsto (cumul p) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg h.p_nonneg).mp hdiv).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_gt_atTop (1 / (1 - q)))).exists
  have le : cumul p n * (1 - q) ≤ 1 := by
    apply le_trans _ (h.escape_bound n)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cumul_le h.f_nonneg hf n) 1)
      (cumul_nonneg h.p_nonneg n)
  exact (not_lt.mpr le) ((div_lt_iff₀ (sub_pos.mpr hq)).mp hn)

/-- The alternative includes defective first-return distributions. -/
theorem recurrence_iff {q : ℝ} (hf : HasSum f q) (hq : q ≤ 1) :
    q = 1 ↔ Tendsto (cumul p) atTop atTop := by
  constructor
  · intro eq
    have ns : ¬ Summable p := by
      intro hs
      have bad := h.green_identity hf hs.hasSum
      simp [eq] at bad
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg h.p_nonneg).mp ns).comp
      (tendsto_add_atTop_nat 1)
  · intro lim
    by_contra neq
    have hs := h.summable_of_escape hf (lt_of_le_of_ne hq neq)
    obtain ⟨n, hn⟩ := (lim.eventually (eventually_gt_atTop (∑' i, p i))).exists
    exact (not_lt.mpr (cumul_le h.p_nonneg hs.hasSum n)) hn

theorem green_sum {q : ℝ} (hf : HasSum f q) (hq : q < 1) :
    HasSum p (1 / (1 - q)) := by
  have hs := (h.summable_of_escape hf hq).hasSum
  rw [← (eq_div_iff (ne_of_gt (sub_pos.mpr hq))).mpr (h.green_identity hf hs)]
  exact hs

end Renewal
end RandomWalks
