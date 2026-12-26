import RandomWalks.WalkDistance

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Independent coordinates at all times, with equality of laws. -/

variable {G H : Type*} (μ : Law G) (ν : Law H)

def tensor : Law (G × H) where
  supp := μ.supp ×ˢ ν.supp
  w p := μ.w p.1 * ν.w p.2
  pos p hp := mul_pos (μ.pos _ (mem_product.mp hp).1) (ν.pos _ (mem_product.mp hp).2)
  off p hp := by
    by_cases hx : p.1 ∈ μ.supp
    · rw [ν.off p.2 (fun hy => hp (mem_product.mpr ⟨hx,hy⟩)),mul_zero]
    rw [μ.off p.1 hx,zero_mul]
  total := by rw [sum_product]; simp only [←mul_sum,ν.total,mul_one,μ.total]

lemma tensor_w (x : G) (y : H) : (μ.tensor ν).w (x,y) = μ.w x * ν.w y := rfl

lemma tensor_avg (f : G × H → ℝ) :
    (μ.tensor ν).avg f = μ.avg (fun x => ν.avg (fun y => f (x,y))) := by
  simp only [avg,tensor,sum_product,mul_sum,mul_assoc]

lemma tensor_entropy : (μ.tensor ν).entropy = μ.entropy + ν.entropy := by
  unfold entropy
  rw [tensor_avg]
  calc
    _ = μ.avg (fun x => ν.avg (fun y => μ.info x + ν.info y)) := by
        refine μ.avg_congr fun x hx => ν.avg_congr fun y hy => ?_
        rw [info,tensor_w,log_mul (μ.pos _ hx).ne' (ν.pos _ hy).ne',neg_add, info, info]
    _ = _ := by simp only [avg_add,avg_const]

variable [Group G] [Group H]

lemma tensor_symm (h : μ.Symmetric) (k : ν.Symmetric) : (μ.tensor ν).Symmetric := by
  rintro ⟨x,y⟩
  change μ.w x⁻¹ * ν.w y⁻¹ = μ.w x * ν.w y
  rw [h x, k y]

lemma tensor_prod (ρ : Law G) (σ : Law H) :
    (μ.tensor ν).prod (ρ.tensor σ) = (μ.prod ρ).tensor (ν.prod σ) := by
  apply mass_ext
  intro f
  simp only [prod_avg,tensor_avg,Prod.mk_mul_mk]
  exact μ.avg_congr fun x _ => avg_exchange ν ρ (fun y u => σ.avg (fun v => f (x*u,y*v)))

lemma tensor_walk (n : ℕ) :
    (μ.tensor ν).walk n = (μ.walk n).tensor (ν.walk n) := by
  induction n with
  | zero =>
    apply mass_ext
    intro f
    simp only [walk,tensor_avg,unit_avg]
    rfl
  | succ n ih => rw [walk,ih,tensor_prod,walk,walk]

lemma tensor_even (h : μ.Symmetric) (k : ν.Symmetric) (n : ℕ) :
    (μ.tensor ν).evenCost n = μ.evenCost n + ν.evenCost n := by
  unfold evenCost info
  rw [tensor_walk]
  change -log ((μ.walk (2*n)).w 1 * (ν.walk (2*n)).w 1) = _
  rw [log_mul (h.return_pos n).ne' (k.return_pos n).ne',neg_add]

lemma tensor_entropy_walk (n : ℕ) :
    ((μ.tensor ν).walk n).entropy = (μ.walk n).entropy + (ν.walk n).entropy := by
  rw [tensor_walk,tensor_entropy]

lemma hold_reach (h : (1:G) ∈ μ.supp) (n : ℕ) : (1:G) ∈ (μ.walk n).supp := by
  induction n with
  | zero => exact one_reach _
  | succ n ih =>
    rw [walk]
    simpa only [one_mul] using pair_mem _ _ h ih

lemma tensor_gen (h : μ.Generates) (k : ν.Generates)
    (hm : (1:G) ∈ μ.supp) (hn : (1:H) ∈ ν.supp) : (μ.tensor ν).Generates := by
  rintro ⟨x,y⟩
  obtain ⟨m,hx⟩ := h x
  obtain ⟨n,hy⟩ := k y
  refine ⟨m+n,?_⟩
  rw [tensor_walk]
  exact mem_product.mpr ⟨by simpa only [mul_one] using reach_mul hx (μ.hold_reach hm n),
    by simpa only [one_mul] using reach_mul (ν.hold_reach hn m) hy⟩

lemma tensor_drift (d : WordLength G) (e : WordLength H) (n : ℕ) :
    (μ.tensor ν).drift (d.pair e) n = μ.drift d n + ν.drift e n := by
  simp only [drift,tensor_walk,tensor_avg,WordLength.pair,Nat.cast_add,avg_add,avg_const]

end RandomWalks.Law
