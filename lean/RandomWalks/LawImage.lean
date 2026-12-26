import RandomWalks.LawEntropy

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Images and entropy of finite laws on arbitrary types. -/

variable {G H K : Type*} (μ : Law G)

def mass (f : G → H) (y : H) : ℝ :=
  μ.avg (fun x => if f x = y then 1 else 0)

lemma atom_le_mass (f : G → H) {x : G} (hx : x ∈ μ.supp) :
    μ.w x ≤ μ.mass f (f x) := by
  simpa only [ite_true, mul_one, mass] using
    μ.weight_le (f := fun z => if f z = f x then 1 else 0) (by intro a _; dsimp; split <;> simp) hx

def image (f : G → H) : Law H where
  supp := μ.supp.image f
  w := μ.mass f
  pos y h := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact lt_of_lt_of_le (μ.pos x hx) (μ.atom_le_mass f hx)
  off y hy := by
    refine (μ.avg_congr (g := fun _ => 0) ?_).trans (μ.avg_const 0)
    intro x hx
    exact if_neg fun e => hy (mem_image.mpr ⟨x,hx,e⟩)
  total := by
    unfold mass avg
    rw [sum_comm]
    refine Eq.trans ?_ μ.total
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum]
    simp [mem_image_of_mem f hx]

lemma image_avg (f : G → H) (u : H → ℝ) :
    (μ.image f).avg u = μ.avg (fun x => u (f x)) := by
  simp only [avg, image, mass, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum]
  simp [ite_mul, mem_image_of_mem f hx]

lemma image_apply (f : G → H) (y : H) :
    (μ.image f).w y = ∑ x ∈ μ.supp, if f x = y then μ.w x else 0 := by
  simp only [image,mass,avg,mul_ite,mul_one,mul_zero]

lemma entropy_image (f : G → H) : (μ.image f).entropy ≤ μ.entropy := by
  unfold entropy
  rw [image_avg]
  exact μ.avg_mono fun x hx => neg_le_neg (log_le_log (μ.pos _ hx) (μ.atom_le_mass f hx))

/-- Entropy is bounded above by cross entropy, including for a subprobability. -/
lemma cross_entropy {q : G → ℝ} (hp : ∀ x ∈ μ.supp, 0 < q x)
    (hq : ∑ x ∈ μ.supp, q x ≤ 1) :
    μ.entropy ≤ μ.avg (fun x => -log (q x)) := by
  have h : (∑ x ∈ μ.supp, μ.w x * μ.info x) -
           (∑ x ∈ μ.supp, μ.w x * (-log (q x))) ≤
           (∑ x ∈ μ.supp, q x) - (∑ x ∈ μ.supp, μ.w x) := by
    rw [←sum_sub_distrib, ←sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    have hp' := μ.pos _ hx
    have h := log_le_sub_one_of_pos (div_pos (hp x hx) hp')
    rw [log_div (hp x hx).ne' hp'.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hp'.le
    rw [mul_sub (μ.w x) (q x / μ.w x), mul_div_cancel₀ _ hp'.ne'] at h'
    unfold info
    linarith
  rw [μ.total] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr hq))

lemma entropy_card : μ.entropy ≤ log μ.supp.card := by
  have hc : (0:ℝ) < μ.supp.card := by exact_mod_cast card_pos.mpr μ.nonempty
  have h := μ.cross_entropy (q := fun _ => (μ.supp.card : ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr hc) (by simp [nsmul_eq_mul,hc.ne'])
  simpa only [log_inv, neg_neg, avg_const] using h

lemma image_walk [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (μ.image f).walk n = (μ.walk n).image f := by
  induction n with
  | zero =>
    apply mass_ext
    intro u
    simp only [walk, unit_avg, image_avg, map_one]
  | succ n ih =>
    rw [walk,ih,walk]
    apply mass_ext
    intro u
    simp only [image_avg,prod_avg,map_mul]

end RandomWalks.Law
