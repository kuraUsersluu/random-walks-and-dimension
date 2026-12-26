import RandomWalks.FiniteDoob

open Finset
open scoped BigOperators
noncomputable section

namespace RandomWalks

/-- A stationary reversible transition law on a finite set.
The initial probabilities are allowed to vanish. -/
structure ReversibleChain (V : Type*) [Fintype V] where
  π : V → ℝ
  K : V → V → ℝ
  π_nonneg : ∀ x, 0 ≤ π x
  π_total : ∑ x, π x = 1
  K_nonneg : ∀ x y, 0 ≤ K x y
  K_total : ∀ x, ∑ y, K x y = 1
  balance : ∀ x y, π x * K x y = π y * K y x

namespace ReversibleChain
open FiniteDoob

abbrev Path (V : Type*) (n : ℕ) := Fin (n+1) → V

variable {V : Type*} {n i : ℕ}

/-- A path is continued by its last state outside its time interval. -/
def state (p : Path V n) (i : ℕ) : V :=
  p ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def extend (p : Path V n) (y : V) : Path V (n+1) :=
  Fin.snoc (α := fun _ => V) p y

lemma state_extend (p : Path V n) (y : V) (hi : i ≤ n) :
    state (extend p y) i = state p i := by
  have h := Fin.snoc_castSucc (α := fun _ => V) y p (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n+1))
  unfold state extend
  simp only [min_eq_left hi, min_eq_left (hi.trans (Nat.le_succ n))]
  exact h

lemma state_last (p : Path V n) (y : V) : state (extend p y) (n+1) = y := by
  unfold state extend
  simp only [min_self]
  exact Fin.snoc_last (α := fun _ => V) y p

def reflect (n : ℕ) : Equiv.Perm (Path V n) where
  toFun p i := p i.rev
  invFun p i := p i.rev
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

lemma state_reflect (p : Path V n) (i : ℕ) :
    state (reflect n p) i = state p (n-i) := by
  let j : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  change p j.rev = p _
  apply congrArg p
  apply Fin.ext
  rw [Fin.val_rev]
  dsimp [j]
  omega

variable [Fintype V] (c : ReversibleChain V)

def weight (p : Path V n) : ℝ :=
  c.π (state p 0) * ∏ i ∈ range n, c.K (state p i) (state p (i+1))

def expect (n : ℕ) (F : (ℕ → V) → ℝ) : ℝ :=
  mean c.weight (fun p : Path V n => F (state p))

lemma weight_nonneg (p : Path V n) : 0 ≤ c.weight p :=
  mul_nonneg (c.π_nonneg _) (prod_nonneg fun _ _ => c.K_nonneg _ _)

lemma weight_extend (p : Path V n) (y : V) :
    c.weight (extend p y) = c.weight p * c.K (state p n) y := by
  rw [weight, weight, prod_range_succ, state_extend p y (Nat.zero_le n),
    state_extend p y (le_refl n), state_last, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [state_extend p y hj'.le, state_extend p y (Nat.succ_le_of_lt hj')]

lemma path_balance (x : ℕ → V) (n : ℕ) :
    c.π (x 0) * (∏ i ∈ range n, c.K (x i) (x (i+1))) =
      c.π (x n) * ∏ i ∈ range n, c.K (x (i+1)) (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih, mul_right_comm,
        c.balance (x n) (x (n+1))]
    ring

lemma weight_reflect (p : Path V n) : c.weight (reflect n p) = c.weight p := by
  rw [weight, weight, c.path_balance (state p), state_reflect, Nat.sub_zero]
  congr 1
  rw [← prod_range_reflect (fun i => c.K (state p (i+1)) (state p i)) n]
  apply prod_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [state_reflect, state_reflect, show n-1-j+1 = n-j by omega,
    show n-1-j = n-(j+1) by omega]

lemma expect_reflect (n : ℕ) (F : (ℕ → V) → ℝ) :
    c.expect n (fun x => F (fun i => x (n-i))) = c.expect n F := by
  unfold expect mean
  apply Fintype.sum_equiv (reflect n)
  intro p
  change c.weight p * F (fun i => state p (n-i)) = c.weight (reflect n p) * F (state (reflect n p))
  rw [weight_reflect, show state (reflect n p) = fun i => state p (n-i) from
    funext (state_reflect p)]

lemma expect_succ (n : ℕ) (F : (ℕ → V) → ℝ) :
    c.expect (n+1) F =
      mean c.weight (fun p : Path V n =>
        ∑ y, c.K (state p n) y * F (state (extend p y))) := by
  unfold expect mean
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+2) => V)),
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change c.weight (extend p y) * F (state (extend p y)) =
    c.weight p * (c.K (state p n) y * F (state (extend p y)))
  rw [weight_extend, mul_assoc]

/-- The conditional expectation at a single transition, tested against
any function of the observed states through its starting time. -/
lemma last_transition {G : (ℕ → V) → ℝ} (hG : Through n G) (f : V → V → ℝ) :
    c.expect (n+1) (fun x => G x * f (x n) (x (n+1))) =
      c.expect n (fun x => G x * ∑ y, c.K (x n) y * f (x n) y) := by
  rw [expect_succ, expect]
  apply mean_congr
  intro p
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [hG _ _ (fun _ hi => state_extend p y hi), state_last,
    state_extend p y le_rfl, mul_left_comm]

lemma expect_prefix {G : (ℕ → V) → ℝ} (hG : Through i G) (hi : i ≤ n) :
    c.expect n G = c.expect i G := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hg : Through k G :=
      fun x y he => hG x y fun j hj => he j (hj.trans hk)
    have hr := c.last_transition hg (fun _ _ => 1)
    simp only [mul_one, c.K_total] at hr
    exact hr.trans ih

theorem conditional {G : (ℕ → V) → ℝ} (hG : Through i G) (hi : i < n)
    (f : V → V → ℝ) :
    c.expect n (fun x => G x * f (x i) (x (i+1))) =
      c.expect i (fun x => G x * ∑ y, c.K (x i) y * f (x i) y) := by
  refine Eq.trans (c.expect_prefix (i := i+1) ?_ hi) (c.last_transition hG f)
  intro x y he
  have e := hG x y fun j hj => he j (by omega)
  simp only [e, he i (by omega), he (i+1) le_rfl]

lemma initial (f : V → ℝ) :
    c.expect 0 (fun x => f (x 0)) = ∑ x, c.π x * f x := by
  unfold expect mean
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) V)
  intro p
  have e : state p 0 = Equiv.funUnique (Fin 1) V p := congrArg p (Subsingleton.elim _ _)
  simp only [weight, e, range_zero, prod_empty, mul_one]

lemma stationary (f : V → ℝ) (hi : i ≤ n) :
    c.expect n (fun x => f (x i)) = ∑ x, c.π x * f x := by
  have hi' : Through i (fun x => f (x i)) := fun x y h => congrArg f (h i le_rfl)
  have h0 : Through 0 (fun x => f (x 0)) := fun x y h => congrArg f (h 0 le_rfl)
  have he := c.expect_reflect i (fun x => f (x 0))
  simp only [Nat.sub_zero] at he
  rw [c.expect_prefix hi' hi, he, c.expect_prefix h0 (Nat.zero_le i), c.initial]

lemma total (n : ℕ) : ∑ p : Path V n, c.weight p = 1 := by
  have h := c.stationary (fun _ => 1) (le_refl n)
  simpa only [expect, mean, mul_one, c.π_total] using h

/-- Reversal of every prefix under the weighted finite path law. -/
theorem reversible (h : V → ℝ) (n : ℕ) : Maxima.Reversible univ c.weight
    (fun p : Path V n => fun i => h (state p i)) n := by
  intro k hk F hF
  let G : (ℕ → V) → ℝ := fun x => F (fun i => h (x i))
  have hg : Through k G :=
    fun x y he => hF _ _ fun i hi => congrArg h (he i hi)
  have hr : Through k (fun x => G (fun i => x (k-i))) :=
    fun x y he => hg _ _ fun i _ => he (k-i) (Nat.sub_le k i)
  change c.expect n (fun x => G (fun i => x (k-i))) = c.expect n G
  rw [c.expect_prefix hr hk, c.expect_reflect, c.expect_prefix hg hk]

end ReversibleChain
end RandomWalks
