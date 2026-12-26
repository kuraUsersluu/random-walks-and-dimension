import RandomWalks.RingGraph

open Finset Filter
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Counting
namespace RegularGraph

variable {U V : Type*}

def q (G : RegularGraph V) (o : V) := ∑' i, G.first o i

lemma diagonal_le (G : RegularGraph V) (o : V) (i : ℕ) :
    G.prob i o o ≤ 1 := by
  rw [G.prob_eq]
  exact G.walk.prob_le_one _ G.walk.norm_le _

lemma prob_nonneg (G : RegularGraph V) (i : ℕ) (x y : V) : 0 ≤ G.prob i x y := by
  induction i generalizing x with
  | zero =>
    rw [prob]
    split <;> norm_num
  | succ i ih =>
    rw [prob]
    exact div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity)

lemma green_q (G : RegularGraph V) (o : V) (hs : Summable (fun i => G.prob i o o)) :
    G.q o = 1 - 1/(∑' i, G.prob i o o) :=
  (G.renewal o).return_value (G.diagonal_le o) hs

lemma green_pos (G : RegularGraph V) (o : V) (hs : Summable (fun i => G.prob i o o)) :
    0 < ∑' i, G.prob i o o :=
  zero_lt_one.trans_le (((G.renewal o).green_ge_one 0).trans
    (cumul_le (G.renewal o).p_nonneg hs.hasSum _))

lemma q_le_one (G : RegularGraph V) (o : V) : G.q o ≤ 1 :=
  ((G.renewal o).first_total (G.diagonal_le o)).2

lemma q_iff (G : RegularGraph V) (o : V) :
    G.q o = 1 ↔ ¬ Summable (fun i => G.prob i o o) :=
  (G.renewal o).return_iff (G.diagonal_le o)

/-- A local bijection of neighbor sets. -/
structure Cover (H : RegularGraph U) (G : RegularGraph V) (π : U → V) : Prop where
  maps : ∀ x y, y ∈ H.nbr x → π y ∈ G.nbr (π x)
  inj : ∀ x, Set.InjOn π (H.nbr x : Set U)
  lift : ∀ x y, y ∈ G.nbr (π x) → ∃ z ∈ H.nbr x, π z = y

namespace Cover
variable {H : RegularGraph U} {G : RegularGraph V} {π : U → V} (c : H.Cover G π)
include c

lemma sum (x : U) (f : V → ℝ) :
    ∑ y ∈ H.nbr x, f (π y) = ∑ z ∈ G.nbr (π x), f z := by
  classical
  have e : (H.nbr x).image π = G.nbr (π x) := by
    ext y
    rw [mem_image]
    exact ⟨fun ⟨z,hz,he⟩ => he ▸ c.maps x z hz,c.lift x y⟩
  rw [←e,sum_image (c.inj x)]

lemma degree (x : U) : H.deg = G.deg := by
  have h := c.sum x (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,H.regular,G.regular] at h
  exact_mod_cast h

/-- Any finite part of a fiber contributes to the projected probability. -/
theorem fiber (x : U) (y : V) (S : Finset U) (hS : ∀ z ∈ S, π z = y) (n : ℕ) :
    ∑ z ∈ S, H.prob n x z ≤ G.prob n (π x) y := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [prob,sum_ite_eq]
    by_cases hx : x ∈ S
    · rw [if_pos hx,if_pos (hS _ hx)]
    · rw [if_neg hx]; split <;> norm_num
  | succ n ih =>
    simp only [prob,←sum_div]
    rw [sum_comm,c.degree x,←c.sum x (fun z => G.prob n z y)]
    exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => ih z) (by positivity)

theorem projected (x z : U) (n : ℕ) :
    H.prob n x z ≤ G.prob n (π x) (π z) := by
  classical
  simpa only [sum_singleton] using c.fiber x (π z) {z} (by simp) n

theorem lower (o : U) : H.q o ≤ G.q (π o) := by
  by_cases hs : Summable (fun n => G.prob n (π o) (π o))
  · have ht := Summable.of_nonneg_of_le (fun i => H.prob_nonneg i o o) (c.projected o o) hs
    rw [H.green_q o ht,G.green_q (π o) hs]
    exact sub_le_sub_left (one_div_le_one_div_of_le (H.green_pos _ ht)
      (ht.tsum_le_tsum (c.projected o o) hs)) _
  · rw [(G.q_iff _).mpr hs]
    exact H.q_le_one _

theorem strict {o z : U} (hz : z ≠ o) (he : π z = π o)
    (ht : Summable (fun n => H.prob n o o))
    (hp : ∃ n, 0 < H.prob n o z) : H.q o < G.q (π o) := by
  classical
  by_cases hs : Summable (fun n => G.prob n (π o) (π o))
  · have h : (∑' i, H.prob i o o) < ∑' i, G.prob i (π o) (π o) := by
      obtain ⟨n,hn⟩ := hp
      refine ht.tsum_lt_tsum (i := n) (c.projected o o) ?_ hs
      have u := c.fiber o (π o) {o,z} (by simp [he]) n
      rw [sum_insert (by simpa using Ne.symm hz),sum_singleton] at u
      exact (lt_add_of_pos_right _ hn).trans_le u
    rw [H.green_q o ht,G.green_q (π o) hs]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (H.green_pos _ ht) h) _
  · rw [(G.q_iff _).mpr hs,H.green_q o ht]
    exact sub_lt_self _ (one_div_pos.mpr (H.green_pos _ ht))

lemma lift_collision {x y : U} (hy : ∃ z, z ≠ y ∧ π z = π y) (hxy : y ∈ H.nbr x) :
    ∃ z, z ≠ x ∧ π z = π x := by
  obtain ⟨z,hz,he⟩ := hy
  have hp : π x ∈ G.nbr (π z) := by
    rw [he]
    exact c.maps y x ((H.undirected _ _).mp hxy)
  obtain ⟨v,hv,hu⟩ := c.lift z _ hp
  refine ⟨v,?_,hu⟩
  intro e
  subst v
  exact hz (c.inj x ((H.undirected _ _).mp hv) hxy he)

lemma propagate {x y : U} (hy : ∃ z, z ≠ y ∧ π z = π y)
    {n : ℕ} (hp : 0 < H.prob n x y) : ∃ z, z ≠ x ∧ π z = π x := by
  classical
  induction n generalizing x with
  | zero =>
    rw [prob] at hp
    split at hp
    · subst x; exact hy
    · exact (lt_irrefl _ hp).elim
  | succ n ih =>
    rw [prob] at hp
    have h : ∃ z ∈ H.nbr x, 0 < H.prob n z y := by
      by_contra! h0
      exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos h0) (Nat.cast_nonneg _))
    obtain ⟨v,hv,hu⟩ := h
    exact c.lift_collision (ih hu) hv

theorem strict_of_not_injective {o : U}
    (ht : Summable (fun n => H.prob n o o))
    (hc : ∀ z, ∃ n, 0 < H.prob n o z)
    (hi : ¬ Function.Injective π) : H.q o < G.q (π o) := by
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x,y,he,hx⟩ := hi
  obtain ⟨n,hn⟩ := hc y
  obtain ⟨z,hz,hu⟩ := c.propagate ⟨x,hx,he⟩ hn
  exact c.strict hz hu ht (hc z)

lemma prob_eq (hi : Function.Injective π) (n : ℕ) (x y : U) :
    H.prob n x y = G.prob n (π x) (π y) := by
  classical
  induction n generalizing x with
  | zero => simp only [prob,hi.eq_iff]
  | succ n ih =>
    rw [prob,prob,c.degree x,←c.sum x (fun z => G.prob n z (π y))]
    exact congrArg (fun v => v / (G.deg:ℝ)) (sum_congr rfl (fun z _ => ih z))

theorem equality_iff {o : U} (ht : Summable (fun n => H.prob n o o))
    (hc : ∀ z, ∃ n, 0 < H.prob n o z) :
    H.q o = G.q (π o) ↔ Function.Injective π := by
  constructor
  · exact fun he => Classical.byContradiction fun hn => (c.strict_of_not_injective ht hc hn).ne he
  · intro hi
    have e : (fun n => H.prob n o o) = (fun n => G.prob n (π o) (π o)) :=
      funext fun n => c.prob_eq hi n o o
    have hs := ht
    rw [e] at hs
    rw [H.green_q _ ht,G.green_q _ hs]
    exact congrArg (fun f : Seq => 1-1/(∑' n, f n)) e

end Cover
end RegularGraph
end Counting
end RandomWalks
