import RandomWalks.LawProduct

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

/-- Information of an atom. It is only tested where its mass is positive. -/
def info (x : G) := - log (μ.w x)
def entropy := μ.avg μ.info

omit [Group G] in
lemma info_nonneg {x : G} (hx : x ∈ μ.supp) : 0 ≤ μ.info x :=
  neg_nonneg.mpr (log_nonpos (μ.pos x hx).le (μ.le_one x))

omit [Group G] in
lemma entropy_nonneg : 0 ≤ μ.entropy := μ.le_avg fun _ hx => μ.info_nonneg hx

variable (ν : Law G)

lemma prod_info {x y : G} (hx : x ∈ μ.supp) (hy : y ∈ ν.supp) :
    (μ.prod ν).info (x*y) ≤ μ.info x + ν.info y := by
  have h := log_le_log (mul_pos (μ.pos _ hx) (ν.pos _ hy)) (μ.pair_le ν hx y)
  rw [log_mul (μ.pos _ hx).ne' (ν.pos _ hy).ne'] at h
  unfold info
  change -log (μ.prob ν (x*y)) ≤ _
  linarith

lemma subadd : (μ.prod ν).entropy ≤ μ.entropy + ν.entropy := by
  unfold entropy
  rw [prod_avg]
  calc
    _ ≤ μ.avg (fun x => ν.avg (fun y => μ.info x + ν.info y)) :=
      μ.avg_mono fun _ hx => ν.avg_mono fun _ hy => μ.prod_info ν hx hy
    _ = _ := by simp only [avg_add,avg_const]

lemma sum_shift (x : G) (f : G → ℝ) (hf : ∀ z ∈ (μ.prod ν).supp, 0 ≤ f z)
    (hx : x ∈ μ.supp) :
    ∑ y ∈ ν.supp, (μ.prod ν).w (x*y)*f (x*y) ≤ (μ.prod ν).avg f := by
  classical
  let S := ν.supp.image (x * ·)
  have hs : S ⊆ (μ.prod ν).supp := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact μ.pair_mem ν hx hy
  have h : ∑ z ∈ S, (μ.prod ν).w z * f z ≤ (μ.prod ν).avg f :=
    sum_le_sum_of_subset_of_nonneg hs (fun z hz _ => mul_nonneg ((μ.prod ν).nonneg z) (hf z hz))
  unfold S at h
  rwa [sum_image (fun _ _ _ _ he => mul_left_cancel he)] at h

def gain (x : G) := ν.avg (fun y => (μ.prod ν).info (x*y) - ν.info y)

lemma entropy_diff : (μ.prod ν).entropy - ν.entropy = μ.avg (μ.gain ν) := by
  unfold gain
  simp only [entropy,prod_avg,avg_sub,avg_const]

/-- Variational bound for the entropy gained from a specified first factor. -/
lemma test_gain {x : G} (hx : x ∈ μ.supp)
    (f : G → ℝ) (hf : ∀ z ∈ (μ.prod ν).supp, 0 ≤ f z)
    (hp : ∀ y ∈ ν.supp, 0 < f (x*y)) :
    ν.avg (fun y => log (f (x*y))) + 1 - (μ.prod ν).avg f ≤ μ.gain ν x := by
  have h : ν.avg (fun y => log (f (x*y)) + 1 -
      ((μ.prod ν).info (x*y) - ν.info y)) ≤ (μ.prod ν).avg f := by
    apply le_trans _ (μ.sum_shift ν x f hf hx)
    refine sum_le_sum fun y hy => ?_
    have hm : x*y ∈ (μ.prod ν).supp := μ.pair_mem ν hx hy
    have ha := (μ.prod ν).pos _ hm
    have hb := ν.pos _ hy
    have hc := hp _ hy
    have t := log_le_sub_one_of_pos (div_pos (mul_pos ha hc) hb)
    rw [log_div (mul_pos ha hc).ne' hb.ne',log_mul ha.ne' hc.ne'] at t
    rw [mul_comm,←le_div_iff₀ hb]
    unfold info
    linarith
  rw [avg_sub,avg_add,avg_const] at h
  unfold gain
  linarith

lemma gain_nonneg {x : G} (hx : x ∈ μ.supp) : 0 ≤ μ.gain ν x := by
  simpa only [log_one,avg_const,zero_add,sub_self] using
    μ.test_gain ν hx (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => one_pos)

lemma more : ν.entropy ≤ (μ.prod ν).entropy := by
  rw [←sub_nonneg,entropy_diff]
  exact μ.le_avg fun _ hx => μ.gain_nonneg ν hx

omit [Group G] in
lemma entropy_bdd : ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ μ.supp, μ.info x ≤ b := by
  obtain ⟨x,hx,he⟩ := exists_max_image μ.supp μ.info μ.nonempty
  exact ⟨μ.info x,μ.info_nonneg hx,he⟩

lemma entropy_zero : (μ.walk 0).entropy = 0 := by
  rw [walk,entropy,unit_avg]
  simp [info,unit]

lemma entropy_mono : Monotone (fun n => (μ.walk n).entropy) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [walk]
  exact μ.more _

lemma entropy_subadd (n m : ℕ) :
    (μ.walk (n+m)).entropy ≤ (μ.walk n).entropy + (μ.walk m).entropy := by
  rw [blocks]
  exact subadd _ _

lemma entropy_mul (m k : ℕ) : (μ.walk (k*m)).entropy ≤ k * (μ.walk m).entropy := by
  induction k with
  | zero => simp [μ.entropy_zero]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (μ.entropy_subadd _ _).trans (add_le_add_left ih _)

lemma entropy_scale {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (μ.walk N).entropy / N ≤ 2 * ((μ.walk m).entropy / m) := by
  let k := N / m + 1
  have e := Nat.mod_add_div N m
  have hsmall := Nat.mod_lt N hm
  have hk : k*m = m * (N/m) + m := by
    unfold k
    rw [Nat.succ_mul,Nat.mul_comm (N/m)]
  have hlo : N ≤ k*m := by omega
  have hhi : k*m ≤ 2*N := by omega
  have hhi' : (k : ℝ)*m ≤ 2*N := by exact_mod_cast hhi
  have hp : 0 < N := hm.trans hmN
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ k*(μ.walk m).entropy * (m : ℝ) :=
      mul_le_mul_of_nonneg_right ((μ.entropy_mono hlo).trans (μ.entropy_mul m k)) (by positivity)
    _ = k * (m:ℝ) * (μ.walk m).entropy := by ring
    _ ≤ 2 * N * (μ.walk m).entropy := mul_le_mul_of_nonneg_right hhi' (entropy_nonneg _)
    _ = _ := by ring

end RandomWalks.Law
