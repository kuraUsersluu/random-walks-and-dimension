import RandomWalks.LawImage

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! A mixture of finite laws. The index type need not be finite. -/

variable {I G : Type*} (η : Law I) (ν : I → Law G)

def mixture : Law G where
  supp := η.supp.biUnion (fun i => (ν i).supp)
  w x := η.avg (fun i => (ν i).w x)
  pos x hx := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact lt_of_lt_of_le (mul_pos (η.pos i hi) ((ν i).pos x hx))
      (η.weight_le (f := fun a => (ν a).w x) (fun a _ => (ν a).nonneg x) hi)
  off x hx := by
    refine (η.avg_congr (g := fun _ => 0) ?_).trans (η.avg_const 0)
    intro i hi
    exact (ν i).off x fun h => hx <| mem_biUnion.mpr ⟨i,hi,h⟩
  total := by
    unfold avg
    rw [sum_comm]
    refine Eq.trans ?_ η.total
    refine sum_congr rfl fun i hi => ?_
    rw [←mul_sum]
    have hs : (ν i).supp ⊆ η.supp.biUnion (fun a => (ν a).supp) :=
      fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
    rw [←sum_subset hs (fun x _ h => (ν i).off x h), (ν i).total, mul_one]

lemma mixture_le {i : I} (hi : i ∈ η.supp) (x : G) :
    η.w i * (ν i).w x ≤ (η.mixture ν).w x :=
  η.weight_le (f := fun a => (ν a).w x) (fun a _ => (ν a).nonneg x) hi

lemma mixture_avg (f : G → ℝ) :
    (η.mixture ν).avg f = η.avg (fun i => (ν i).avg f) := by
  simp only [mixture,avg,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←mul_sum]
  have hs : (ν i).supp ⊆ η.supp.biUnion (fun a => (ν a).supp) :=
    fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  rw [←sum_subset hs (f := fun x => (ν i).w x * f x)
    (fun x _ h => by dsimp; rw [(ν i).off x h, zero_mul])]

lemma mixture_entropy_le :
    (η.mixture ν).entropy ≤ η.entropy + η.avg (fun i => (ν i).entropy) := by
  unfold entropy
  rw [mixture_avg, ←avg_add]
  refine η.avg_mono fun i hi => ?_
  rw [←(ν i).avg_const (η.info i),←avg_add]
  refine (ν i).avg_mono fun x hx => ?_
  have h := log_le_log (mul_pos (η.pos _ hi) ((ν i).pos _ hx)) (η.mixture_le ν hi x)
  rw [log_mul (η.pos _ hi).ne' ((ν i).pos _ hx).ne'] at h
  unfold info
  linarith

lemma le_mixture_entropy :
    η.avg (fun i => (ν i).entropy) ≤ (η.mixture ν).entropy := by
  rw [entropy,mixture_avg]
  refine η.avg_mono fun i hi => ?_
  apply (ν i).cross_entropy (q := (η.mixture ν).w) _ ((η.mixture ν).weigh _)
  exact fun x hx => lt_of_lt_of_le (mul_pos (η.pos _ hi) ((ν i).pos _ hx))
    (η.mixture_le ν hi x)

def coin : Law Bool where
  supp := univ
  w _ := 1/2
  pos := by intros; norm_num
  off := by simp
  total := by simp

def half (μ ν : Law G) := coin.mixture (fun b => if b then μ else ν)

lemma half_avg (μ ν : Law G) (f : G → ℝ) :
    (μ.half ν).avg f = (μ.avg f + ν.avg f)/2 := by
  rw [half,mixture_avg]
  simp [coin,avg]
  ring

lemma half_w (μ ν : Law G) (x : G) :
    (μ.half ν).w x = (μ.w x + ν.w x)/2 := by
  rw [←test,half_avg,test,test]

end RandomWalks.Law
