import RandomWalks.PowerAt

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! Comparison of positive exponents and multiplication of sequences. -/
namespace growth
variable {a b : ℝ}

lemma in_parameter (hab : a ≤ b) (n : ℕ) : growth a n ≤ growth b n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (log_natCast_nonneg _))

lemma power (ha : 0 < a) : PowerAt (growth a) a :=
  ⟨ha,fun _ _ h => Eventually.of_forall (in_parameter h.le),
    fun _ h => Eventually.of_forall (in_parameter h.le)⟩

lemma at_one {n : ℕ} (hn : 0 < n) : growth 1 n = n := by
  rw [growth,one_mul,exp_log (by positivity)]

lemma plus (a b : ℝ) (n : ℕ) : growth (a+b) n = growth a n * growth b n := by
  rw [growth,add_mul,exp_add]
  rfl

end growth

namespace PowerAt
variable {f g : ℕ → ℝ} {a b C B : ℝ}

lemma compare (hf : PowerAt f a) (hg : PowerAt g b) (hc : 0 < C)
    (hl : ∀ᶠ n in atTop, f n ≤ C * g n + B) : a ≤ b := by
  by_contra! h
  obtain ⟨p,hp,hpa⟩ := exists_between h
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  obtain ⟨n,h1,h2,h3⟩ := ((hf.lower_transfer hc hl (hg.positive.trans hp) hpa).and
    ((hg.upper q hq).and (growth.absorb hqp 2))).exists
  linarith [growth.pos q n]

lemma of_le (hf : PowerAt f a) (hg : PowerAt g b)
    (hl : ∀ n, f n ≤ g n) : a ≤ b :=
  hf.compare hg (C := 1) (B := 0) one_pos (Eventually.of_forall fun n => by simpa using hl n)

lemma mul (hf : PowerAt f a) (hg : PowerAt g b) :
    PowerAt (fun n => f n * g n) (a+b) := by
  have hf' := (exp_iff hf.positive).mp hf
  have hg' := (exp_iff hg.positive).mp hg
  rw [exp_iff (add_pos hf.positive hg.positive)]
  refine ⟨?_, (hf'.2.add hg'.2).congr' ?_⟩
  · filter_upwards [hf'.1,hg'.1] with n hn hm
    exact mul_pos hn hm
  · filter_upwards [hf'.1,hg'.1] with n hn hm
    rw [log_mul hn.ne' hm.ne',add_div]

theorem nat : PowerAt (fun n : ℕ => (n:ℝ)) 1 := by
  apply (growth.power one_pos).transfer (C := 1) (D := 1) (A := 0) (B := 0) one_pos one_pos
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp [growth.at_one hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    simp [growth.at_one hn]

end PowerAt

end RandomWalks
