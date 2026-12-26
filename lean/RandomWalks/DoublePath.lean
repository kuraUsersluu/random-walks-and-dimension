import RandomWalks.HittingSeries

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Hitting

/-- Two internally disjoint paths of length L j + 1 run from hub j
to hub j+1. The first edge has index zero. The two paths may have
different edge resistances but each has total resistance 2 l j. -/
structure Arms where
  L : ℕ → ℕ
  long : ∀ j, 1 ≤ L j
  r : ℕ → Bool → ℕ → ℝ
  rp : ∀ j b i, 0 < r j b i
  l : Seq
  lp : ∀ j, 0 < l j
  total : ∀ j b, ∑ i ∈ range (L j+1), r j b i = 2*l j

namespace Arms
variable (A : Arms)

inductive Vertex (A : Arms) where
  | hub (j : ℕ)
  | middle (j : ℕ) (b : Bool) (i : Fin (A.L j))
open Vertex

def site (j : ℕ) (b : Bool) : ℕ → Vertex A
  | 0 => hub j
  | i+1 => if hi : i < A.L j then middle j b ⟨i,hi⟩ else hub (j+1)

def base (j : ℕ) := ∑ i ∈ range j, A.l i

def H : Vertex A → ℝ
  | hub j => A.base j
  | middle j b i => A.base j + (∑ t ∈ range (i.val+1), A.r j b t)/2

lemma base_succ (j : ℕ) : A.base (j+1) = A.base j + A.l j := sum_range_succ _ _

lemma base_mono : Monotone A.base := by
  apply monotone_nat_of_le_succ
  intro j
  rw [base_succ]
  exact le_add_of_nonneg_right (A.lp _).le

lemma site_height (j : ℕ) (b : Bool) {i : ℕ} (hi : i ≤ A.L j+1) :
    A.H (A.site j b i) = A.base j + (∑ t ∈ range i, A.r j b t)/2 := by
  cases i with
  | zero => simp [site,H]
  | succ i =>
    rw [site]
    split
    · rfl
    · rename_i hz
      rw [H,base_succ,show i = A.L j by omega,A.total]
      ring

lemma site_step (j : ℕ) (b : Bool) {i : ℕ} (hi : i ≤ A.L j) :
    A.H (A.site j b (i+1)) = A.H (A.site j b i) + A.r j b i / 2 := by
  rw [A.site_height _ _ (by omega),A.site_height _ _ (by omega),sum_range_succ]
  ring

lemma site_inner (j : ℕ) (b : Bool) (i : Fin (A.L j)) :
    A.site j b (i.val+1) = middle j b i := by rw [site,dif_pos i.isLt]

lemma site_end (j : ℕ) (b : Bool) :
    A.site j b (A.L j+1) = hub (j+1) := by simp [site]

def outWeight (j : ℕ) : ℝ := (A.r j false 0)⁻¹ + (A.r j true 0)⁻¹
def inWeight (j : ℕ) : ℝ := (A.r j false (A.L j))⁻¹ + (A.r j true (A.L j))⁻¹

lemma out_pos (j : ℕ) : 0 < A.outWeight j :=
  add_pos (inv_pos.mpr (A.rp _ _ _)) (inv_pos.mpr (A.rp _ _ _))

lemma in_pos (j : ℕ) : 0 < A.inWeight j :=
  add_pos (inv_pos.mpr (A.rp _ _ _)) (inv_pos.mpr (A.rp _ _ _))

def outRow (j : ℕ) : Row (Vertex A) :=
  Row.mix (Row.atPoint (A.site j false 1)) (Row.atPoint (A.site j true 1))
    (inv_pos.mpr (A.rp j false 0)) (inv_pos.mpr (A.rp j true 0))

def inRow (j : ℕ) : Row (Vertex A) :=
  Row.mix (Row.atPoint (A.site j false (A.L j))) (Row.atPoint (A.site j true (A.L j)))
    (inv_pos.mpr (A.rp j false (A.L j))) (inv_pos.mpr (A.rp j true (A.L j)))

/-- Ordinary random walk, choosing a neighbor with probability
proportional to the conductance of its incident edge. -/
def walk : Vertex A → Row (Vertex A)
  | hub 0 => A.outRow 0
  | hub (j+1) => Row.mix (A.inRow j) (A.outRow (j+1)) (A.in_pos j) (A.out_pos (j+1))
  | middle j b i => Row.mix (Row.atPoint (A.site j b i.val)) (Row.atPoint (A.site j b (i.val+2)))
      (inv_pos.mpr (A.rp j b i.val)) (inv_pos.mpr (A.rp j b (i.val+1)))

lemma out_eval (j : ℕ) :
    (A.outRow j).eval A.H = A.H (hub j) + (A.outWeight j)⁻¹ := by
  have e (b : Bool) : A.H (A.site j b 1) = A.H (hub j) + A.r j b 0/2 :=
    A.site_step j b (Nat.zero_le _)
  have hp := A.out_pos j
  change ((A.r j false 0)⁻¹ * A.H (A.site j false 1) +
    (A.r j true 0)⁻¹ * A.H (A.site j true 1)) / A.outWeight j = _
  rw [e,e,div_eq_iff hp.ne',add_mul,inv_mul_cancel₀ hp.ne',outWeight]
  have hx := A.rp j false 0
  have hy := A.rp j true 0
  field_simp
  ring

lemma in_eval (j : ℕ) :
    (A.inRow j).eval A.H = A.H (hub (j+1)) - (A.inWeight j)⁻¹ := by
  have e (b : Bool) : A.H (A.site j b (A.L j)) =
      A.H (hub (j+1)) - A.r j b (A.L j)/2 := by
    have t := A.site_step j b (le_refl (A.L j))
    rw [site_end] at t
    linarith
  have hp := A.in_pos j
  change ((A.r j false (A.L j))⁻¹ * A.H (A.site j false (A.L j)) +
    (A.r j true (A.L j))⁻¹ * A.H (A.site j true (A.L j))) / A.inWeight j = _
  rw [e,e,div_eq_iff hp.ne',sub_mul,inv_mul_cancel₀ hp.ne',inWeight]
  have hx := A.rp j false (A.L j)
  have hy := A.rp j true (A.L j)
  field_simp
  ring

theorem harm (x : Vertex A) (hx : x ≠ hub 0) :
    (A.walk x).eval A.H = A.H x := by
  cases x with
  | hub j =>
    cases j with
    | zero => contradiction
    | succ j =>
      have hp := A.in_pos j
      have hq := A.out_pos (j+1)
      simp only [walk,Row.mix,in_eval,out_eval]
      field_simp
      ring
  | middle j b i =>
    have hp := A.rp j b i.val
    have hq := A.rp j b (i.val+1)
    have e := A.site_step j b i.isLt.le
    have u := A.site_step j b (Nat.succ_le_of_lt i.isLt)
    rw [site_inner] at e u
    rw [walk,Row.mix,Row.atPoint,Row.atPoint]
    dsimp only
    rw [u,e]
    field_simp
    ring

theorem down (x : Vertex A) (hx : x ≠ hub 0) :
    ∃ y, A.H y < A.H x ∧ (A.walk x).uses y := by
  cases x with
  | hub j =>
    cases j with
    | zero => contradiction
    | succ j =>
      refine ⟨A.site j false (A.L j),?_,?_⟩
      · have t := A.site_step j false (le_refl (A.L j))
        rw [site_end] at t
        linarith only [t,A.rp j false (A.L j)]
      · rw [walk,inRow]
        exact Row.uses_left _ _ (Row.uses_left _ _ (Row.uses_point _))
  | middle j b i =>
    refine ⟨A.site j b i.val,?_,?_⟩
    · have t := A.site_step j b i.isLt.le
      rw [site_inner] at t
      linarith only [t,A.rp j b i.val]
    · rw [walk]
      exact Row.uses_left _ _ (Row.uses_point _)

def level : Vertex A → ℕ
  | hub j => j
  | middle j _ _ => j

theorem between (x : Vertex A) :
    A.base (A.level x) ≤ A.H x ∧ A.H x ≤ A.base (A.level x+1) := by
  cases x with
  | hub j => exact ⟨le_rfl,A.base_mono (Nat.le_succ _)⟩
  | middle j b i =>
    rw [level,H,base_succ]
    have t := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.succ_le_succ i.isLt.le)) (fun l _ _ => (A.rp j b l).le)
    rw [A.total] at t
    exact ⟨le_add_of_nonneg_right (div_nonneg (sum_nonneg fun l _ => (A.rp _ _ _).le)
      (by norm_num)),add_le_add le_rfl (by linarith only [t])⟩

theorem levels : Levels A.walk (hub 0) A.H A.l := by
  classical
  refine ⟨A.lp,by simp [H,base],A.harm,A.down,?_,fun x =>
    ⟨A.level x,(A.between x).2⟩⟩
  intro n
  let layer (j : ℕ) : Finset (Vertex A) :=
    insert (hub j) ((univ : Finset (Bool × Fin (A.L j))).image fun p => middle j p.1 p.2)
  refine ⟨(range (n+1)).biUnion layer,?_⟩
  intro x hx
  have t : A.level x < n+1 := by
    by_contra! hn
    exact hx.not_ge ((A.base_mono hn).trans (A.between x).1)
  apply mem_biUnion.mpr
  refine ⟨A.level x,mem_range.mpr t,?_⟩
  cases x with
  | hub j => exact mem_insert_self _ _
  | middle j b i =>
    exact mem_insert_of_mem (mem_image.mpr ⟨(b,i),mem_univ _,rfl⟩)

theorem return_iff :
    returnProb A.walk (hub 0) = 1 ↔ ¬ Summable A.l := by
  apply A.levels.recurrent
  rw [walk,A.out_eval]
  have hp := A.out_pos 0
  simpa [H,base] using inv_pos.mpr hp

theorem return_value (hs : Summable A.l) :
    returnProb A.walk (hub 0) = 1 - 1/(A.outWeight 0 * ∑' j, A.l j) := by
  rw [A.levels.finite_value hs,walk,out_eval,H,show A.base 0 = 0 by simp [base],zero_add]
  ring

end Arms
end Hitting
end RandomWalks
