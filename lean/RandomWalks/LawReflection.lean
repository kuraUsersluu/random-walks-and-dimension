import RandomWalks.LawMixture

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Symmetry, generation and even return probabilities. -/

variable {G H : Type*} [Group G] [Group H] {μ ν : Law G}

def Symmetric (μ : Law G) : Prop := ∀ g, μ.w g⁻¹ = μ.w g

def Generates (μ : Law G) : Prop := ∀ g, ∃ n, g ∈ (μ.walk n).supp

lemma Symmetric.inv_mem (h : μ.Symmetric) {x : G} (hx : x ∈ μ.supp) : x⁻¹ ∈ μ.supp := by
  rw [μ.mem,h x]
  exact μ.pos _ hx

lemma Symmetric.avg_inv (h : μ.Symmetric) (f : G → ℝ) :
    μ.avg (fun x => f x⁻¹) = μ.avg f := by
  unfold avg
  refine sum_bij (fun x _ => x⁻¹) (fun _ hx => h.inv_mem hx)
    (fun x _ y _ he => inv_injective he) ?_ ?_
  · exact fun y hy => ⟨y⁻¹, h.inv_mem hy, inv_inv y⟩
  · intro x _
    rw [h x]

lemma symmetric_of_avg (h : ∀ f : G → ℝ, μ.avg (fun x => f x⁻¹) = μ.avg f) : μ.Symmetric := by
  intro g
  simpa only [inv_eq_iff_eq_inv,test] using h (fun x => if x = g then 1 else 0)

lemma avg_exchange {U V : Type*} (M : Law U) (N : Law V) (f : U → V → ℝ) :
    M.avg (fun x => N.avg (f x)) = N.avg (fun y => M.avg (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma Symmetric.walk_symm (h : μ.Symmetric) (n : ℕ) : (μ.walk n).Symmetric := by
  induction n with
  | zero =>
    apply symmetric_of_avg
    intro f
    simp only [walk,unit_avg,inv_one]
  | succ n ih =>
    apply symmetric_of_avg
    intro f
    rw [walk,prod_avg]
    simp only [mul_inv_rev]
    rw [avg_exchange μ (μ.walk n) (fun x y => f (y⁻¹ * x⁻¹))]
    have e (y : G) : μ.avg (fun x => f (y⁻¹*x⁻¹)) = μ.avg (fun x => f (y⁻¹*x)) :=
      h.avg_inv (fun x => f (y⁻¹*x))
    simp only [e]
    rw [ih.avg_inv (fun y => μ.avg (fun x => f (y*x))), ←prod_avg]
    exact congrArg (fun ρ : Law G => ρ.avg f) (by rw [show (μ.walk n).prod μ = μ.walk (n+1) from by rw [blocks,walk_one], walk])

lemma reach_mul {g h : G} {m n : ℕ}
    (hg : g ∈ (μ.walk m).supp) (hh : h ∈ (μ.walk n).supp) :
    g*h ∈ (μ.walk (m+n)).supp := by
  rw [blocks]
  exact pair_mem _ _ hg hh

lemma one_reach (μ : Law G) : (1:G) ∈ (μ.walk 0).supp := by
  simp only [walk,unit,mem_singleton]

lemma sub_reach {g : G} (hg : g ∈ μ.supp) : ∃ n, g ∈ (μ.walk n).supp :=
  ⟨1, by rwa [walk_one]⟩

lemma gen_induction (h : μ.Generates) {P : G → Prop} (h0 : P 1)
    (hs : ∀ x ∈ μ.supp, ∀ y, P y → P (x*y)) (g : G) : P g := by
  obtain ⟨n,hn⟩ := h g
  induction n generalizing g with
  | zero =>
    simp [walk,unit] at hn
    rwa [hn]
  | succ n ih =>
    change g ∈ μ.ends (μ.walk n) at hn
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact hs x hx y (ih y hy)

def collision {U : Type*} (M : Law U) := M.avg M.w

lemma collision_pos {U : Type*} (M : Law U) : 0 < M.collision := by
  obtain ⟨x,hx⟩ := M.nonempty
  exact lt_of_lt_of_le (mul_pos (M.pos _ hx) (M.pos _ hx))
    (M.weight_le (f := M.w) (fun a _ => M.nonneg a) hx)

lemma Symmetric.return_eq (h : μ.Symmetric) (n : ℕ) :
    (μ.walk (2*n)).w 1 = (μ.walk n).collision := by
  rw [two_mul,blocks,prod_w]
  simpa only [mul_one,collision] using (h.walk_symm n).avg_inv (μ.walk n).w

lemma Symmetric.return_pos (h : μ.Symmetric) (n : ℕ) : 0 < (μ.walk (2*n)).w 1 := by
  rw [h.return_eq]
  exact collision_pos _

lemma collision_image {U V : Type*} (M : Law U) (f : U → V) :
    M.collision ≤ (M.image f).collision := by
  rw [collision, collision, image_avg]
  exact M.avg_mono (fun _ hx => M.atom_le_mass f hx)

lemma collision_sum {U : Type*} (M : Law U) (S : Finset U) :
    ∑ x ∈ S, M.w x ^ 2 ≤ M.collision := by
  have he : (∑ x ∈ S, M.w x ^ 2) = ∑ x ∈ S ∩ M.supp, M.w x ^ 2 := by
    symm
    refine sum_subset inter_subset_left fun x hx hn => ?_
    rw [M.off x fun h => hn (mem_inter.mpr ⟨hx,h⟩)]
    norm_num
  rw [he]
  simp only [collision,avg,pow_two]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => mul_self_nonneg _)

lemma collision_prod (μ : Law G) (g : G) :
    (μ.prod μ).w g ≤ μ.collision := by
  let F (x : G) := x⁻¹ * g
  have ha := μ.collision_sum μ.supp
  have hb := μ.collision_sum (μ.supp.image F)
  have hf : Set.InjOn F μ.supp := by
    intro x _ y _ h
    exact inv_injective (mul_right_cancel h)
  rw [sum_image hf] at hb
  have hc : 2 * (μ.prod μ).w g ≤
      (∑ x ∈ μ.supp, μ.w x ^ 2) + ∑ x ∈ μ.supp, μ.w (F x) ^ 2 := by
    rw [prod_w,avg,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    dsimp only [F]
    nlinarith [sq_nonneg (μ.w x - μ.w (x⁻¹*g))]
  linarith

lemma Symmetric.after_even (h : μ.Symmetric) {n m : ℕ} (hn : 2*n ≤ m) (g : G) :
    (μ.walk m).w g ≤ (μ.walk (2*n)).w 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [h.return_eq,add_comm,blocks,prod_w]
  refine avg_le _ fun x _ => ?_
  rw [two_mul,blocks]
  exact collision_prod _ _

lemma Symmetric.even_anti (h : μ.Symmetric) :
    Antitone (fun n => (μ.walk (2*n)).w 1) :=
  fun _ _ hm => h.after_even (Nat.mul_le_mul_left _ hm) _

def evenCost (μ : Law G) (n : ℕ) := (μ.walk (2*n)).info 1

lemma Symmetric.evenCost_nonneg (h : μ.Symmetric) (n : ℕ) :
    0 ≤ μ.evenCost n :=
  info_nonneg _ ((mem _).mpr (h.return_pos n))

lemma Symmetric.evenCost_mono (h : μ.Symmetric) : Monotone μ.evenCost :=
  fun _ _ hn => neg_le_neg (log_le_log (h.return_pos _) (h.even_anti hn))

lemma Symmetric.evenCost_subadd (h : μ.Symmetric) (m n : ℕ) :
    μ.evenCost (m+n) ≤ μ.evenCost m + μ.evenCost n := by
  unfold evenCost
  rw [mul_add,blocks]
  simpa only [one_mul] using (μ.walk (2*m)).prod_info (μ.walk (2*n))
    ((mem _).mpr (h.return_pos m)) ((mem _).mpr (h.return_pos n))

lemma Symmetric.evenCost_mul (h : μ.Symmetric) (m k : ℕ) :
    μ.evenCost (k*m) ≤ k * μ.evenCost m := by
  induction k with
  | zero => simp [evenCost,info,walk,unit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (h.evenCost_subadd _ _).trans (add_le_add_left ih _)

lemma Symmetric.evenCost_scale (h : μ.Symmetric) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (m:ℝ)*μ.evenCost n ≤ 2*n*μ.evenCost m := by
  let k := n/m + 1
  have e := Nat.mod_add_div n m
  have b := Nat.mod_lt n hm
  have e' : k*m = m*(n/m)+m := by unfold k; rw [Nat.succ_mul, Nat.mul_comm (n/m)]
  have h1 : n ≤ k*m := by omega
  have h2 : k*m ≤ 2*n := by omega
  calc
    _ ≤ m*(k*μ.evenCost m) :=
      mul_le_mul_of_nonneg_left ((h.evenCost_mono h1).trans (h.evenCost_mul _ _)) (by positivity)
    _ = (k:ℝ)*m*μ.evenCost m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (h.evenCost_nonneg _)

end RandomWalks.Law
