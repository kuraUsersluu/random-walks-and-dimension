import RandomWalks.CoverReturn

open Finset Filter
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace RegularGraph
open Hitting

variable {V : Type*} (G : RegularGraph V) (o : V)

/-- Neighbor averaging as a row acting on an arbitrary real function. -/
def rowAt (x : V) : Row V where
  eval u := (∑ y ∈ G.nbr x, u y)/(G.deg:ℝ)
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)
  affine u a b := by
    have hp : 0 < (G.deg:ℝ) := by exact_mod_cast G.positive
    rw [sum_add_distrib,sum_const,G.regular,nsmul_eq_mul,←mul_sum]
    field_simp
  continuous h := (tendsto_finset_sum _ (fun i _ => h i)).div_const _

lemma at_eval (x : V) (u : V → ℝ) :
    (G.rowAt x).eval u = (∑ y ∈ G.nbr x, u y)/(G.deg:ℝ) := rfl

lemma row_uses {x y : V} (h : y ∈ G.nbr x) : (G.rowAt x).uses y := by
  intro u v huv hy
  exact div_lt_div_of_pos_right
    (sum_lt_sum (fun z _ => huv z) ⟨y,h,hy⟩)
    (by exact_mod_cast G.positive : 0 < (G.deg:ℝ))

lemma hit_eq (x : V) (n : ℕ) :
    hit G.rowAt o n x = ∑ i ∈ range (n+1), G.avoid o i x := by
  classical
  induction n generalizing x with
  | zero => simp [hit,avoid]
  | succ n ih =>
    by_cases hx : x = o
    · rw [sum_range_succ,←ih]
      subst x
      have z : hit G.rowAt o n o = 1 := by cases n <;> simp [hit]
      simp [hit,avoid,z]
    · rw [sum_range_succ']
      simp only [hit,avoid,hx,if_false,add_zero,at_eval,ih,←sum_div]
      rw [sum_comm]

lemma byTime_eq (n : ℕ) : byTime G.rowAt o n = cumul (G.first o) (n+1) := by
  rw [byTime,at_eval,cumul,sum_range_succ']
  simp only [first,hit_eq,←sum_div,add_zero]
  rw [sum_comm]

theorem q_eq : G.q o = returnProb G.rowAt o := by
  have hf := ((G.renewal o).first_total (G.diagonal_le o)).1
  have ht : Tendsto (byTime G.rowAt o) atTop (𝓝 (G.q o)) := by
    rw [funext (G.byTime_eq o)]
    exact (cumul_limit hf.hasSum).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht (Hitting.return_limit G.rowAt o)

/-- Reachability in finite time. For an undirected regular graph
this is the ordinary notion of connectedness from the root. -/
def rooted : Prop := ∀ x, ∃ n, 0 < G.prob n x o

open scoped Classical in
def depth (x : V) : ℕ :=
  if h : ∃ n, 0 < G.prob n x o then Nat.find h else 0

variable {G o} (hc : G.rooted o)
include hc

lemma reach_depth (x : V) : 0 < G.prob (G.depth o x) x o := by
  classical
  rw [depth,dif_pos (hc x)]
  exact Nat.find_spec (hc x)

lemma depth_le {n : ℕ} {x : V} (h : 0 < G.prob n x o) : G.depth o x ≤ n := by
  classical
  rw [depth,dif_pos (hc x)]
  exact Nat.find_min' (hc x) h

lemma depth_root : G.depth o o = 0 :=
  Nat.eq_zero_of_le_zero (depth_le hc (by simp [prob]))

lemma depth_zero {x : V} : G.depth o x = 0 ↔ x = o := by
  classical
  refine ⟨fun h => ?_,fun e => e.symm ▸ depth_root hc⟩
  have he := reach_depth hc x
  rw [h,prob] at he
  split at he
  · assumption
  · exact (lt_irrefl _ he).elim

lemma depth_edge {x y : V} (hy : y ∈ G.nbr x) : G.depth o y ≤ G.depth o x+1 := by
  apply depth_le hc
  rw [prob]
  apply div_pos _ (by exact_mod_cast G.positive : 0 < (G.deg:ℝ))
  exact (reach_depth hc x).trans_le (single_le_sum (fun z _ => G.prob_nonneg (G.depth o x) z o)
    ((G.undirected x y).mp hy))

lemma predecessor {x : V} (hx : x ≠ o) :
    ∃ y ∈ G.nbr x, G.depth o y + 1 = G.depth o x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt (depth_zero hc).mp hx)
  have hp := reach_depth hc x
  rw [hn,prob] at hp
  have h : ∃ y ∈ G.nbr x, 0 < G.prob n y o := by
    by_contra! hz
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos hz) (by positivity))
  obtain ⟨y,hy,he⟩ := h
  have h1 := depth_le hc he
  have h2 := depth_edge hc ((G.undirected _ _).mp hy)
  exact ⟨y,hy,by omega⟩

lemma finite_ball (k : ℕ) : ∃ S : Finset V, ∀ x, G.depth o x ≤ k → x ∈ S := by
  classical
  induction k with
  | zero => exact ⟨{o},fun x hx => mem_singleton.mpr ((depth_zero hc).mp (by omega))⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨insert o (T.biUnion G.nbr),?_⟩
    intro x hx
    by_cases ho : x = o
    · exact mem_insert.mpr (Or.inl ho)
    obtain ⟨y,hy,he⟩ := predecessor hc ho
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨y,hT _ (by omega),(G.undirected _ _).mp hy⟩)

end RegularGraph
end Counting
end RandomWalks
