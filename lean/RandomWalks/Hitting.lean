import RandomWalks.DimensionKernel

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Hitting

/-- A row of a transition matrix, represented by its averaging
operation. The concrete rows below use positive conductances. -/
structure Row (V : Type*) where
  eval : (V → ℝ) → ℝ
  mono : ∀ {u v}, (∀ x, u x ≤ v x) → eval u ≤ eval v
  affine : ∀ (u : V → ℝ) (a b : ℝ), eval (fun x => a + b*u x) = a + b*eval u
  continuous : ∀ {u : ℕ → V → ℝ} {v : V → ℝ},
    (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) →
    Tendsto (fun n => eval (u n)) atTop (𝓝 (eval v))

variable {V : Type*}
namespace Row

def atPoint (x : V) : Row V where
  eval u := u x
  mono h := h x
  affine _ _ _ := rfl
  continuous h := h x

def mix (x y : Row V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Row V where
  eval u := (a*x.eval u + b*y.eval u)/(a+b)
  mono h := div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (x.mono h) ha.le)
      (mul_le_mul_of_nonneg_left (y.mono h) hb.le)) (by positivity)
  affine u c d := by
    rw [x.affine,y.affine,div_eq_iff (by positivity)]
    field_simp
    ring
  continuous h := (((x.continuous h).const_mul a).add ((y.continuous h).const_mul b)).div_const _

def uses (p : Row V) (z : V) : Prop :=
  ∀ u v : V → ℝ, (∀ x, u x ≤ v x) → u z < v z → p.eval u < p.eval v

lemma uses_point (x : V) : (atPoint x).uses x := fun _ _ _ h => h

lemma uses_left {x y : Row V} {a b : ℝ} {z : V} (ha : 0 < a) (hb : 0 < b)
    (h : x.uses z) : (mix x y ha hb).uses z := by
  intro u v he hl
  exact div_lt_div_of_pos_right
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h u v he hl) ha)
      (mul_le_mul_of_nonneg_left (y.mono he) hb.le)) (by positivity)

lemma uses_right {x y : Row V} {a b : ℝ} {z : V} (ha : 0 < a) (hb : 0 < b)
    (h : y.uses z) : (mix x y ha hb).uses z := by
  intro u v he hl
  exact div_lt_div_of_pos_right
    (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (x.mono he) ha.le)
      (mul_lt_mul_of_pos_left (h u v he hl) hb)) (by positivity)

lemma constant (p : Row V) (a : ℝ) : p.eval (fun _ => a) = a := by
  simpa using p.affine (fun _ => 0) a 0

lemma add (p : Row V) (u : V → ℝ) (a : ℝ) :
    p.eval (fun x => a + u x) = a + p.eval u := by simpa using p.affine u a 1

end Row

variable (P : V → Row V) (o : V)

open scoped Classical in
/-- Probability of hitting o by time n, allowing a hit at time zero. -/
def hit : ℕ → V → ℝ
  | 0, x => if x = o then 1 else 0
  | n+1, x => if x = o then 1 else (P x).eval (hit n)

def ever (x : V) : ℝ := ⨆ n, hit P o n x

/-- Probability of a positive-time return by time n+1. -/
def byTime (n : ℕ) := (P o).eval (hit P o n)

/-- The first step is taken before the target can be hit. -/
def returnProb := (P o).eval (ever P o)

theorem hit_bounds (n : ℕ) (x : V) : 0 ≤ hit P o n x ∧ hit P o n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [hit]; split <;> norm_num
  | succ n ih =>
    rw [hit]
    split
    · norm_num
    exact ⟨((P x).constant 0).ge.trans ((P x).mono (fun y => (ih y).1)),
      ((P x).mono (fun y => (ih y).2)).trans_eq ((P x).constant 1)⟩

theorem hit_mono (x : V) : Monotone (fun n => hit P o n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero =>
    by_cases h : x = o
    · simp [hit,h]
    · rw [hit,if_neg h]; exact (hit_bounds P o 1 x).1
  | succ n ih =>
    simp only [hit]
    split
    · exact le_rfl
    · exact (P x).mono ih

theorem hit_limit (x : V) : Tendsto (fun n => hit P o n x) atTop (𝓝 (ever P o x)) :=
  tendsto_atTop_ciSup (hit_mono P o x) ⟨1,by
    rintro _ ⟨n,rfl⟩
    exact (hit_bounds P o n x).2⟩

theorem ever_bounds (x : V) : 0 ≤ ever P o x ∧ ever P o x ≤ 1 :=
  ⟨ge_of_tendsto (hit_limit P o x) (Eventually.of_forall fun n => (hit_bounds P o n x).1),
    le_of_tendsto (hit_limit P o x) (Eventually.of_forall fun n => (hit_bounds P o n x).2)⟩

theorem ever_origin : ever P o o = 1 := by
  apply tendsto_nhds_unique (hit_limit P o o)
  have e : (fun n => hit P o n o) = fun _ => 1 := by
    funext n
    cases n <;> simp [hit]
  rw [e]
  exact tendsto_const_nhds

theorem harmonic {x : V} (h : x ≠ o) : (P x).eval (ever P o) = ever P o x := by
  apply tendsto_nhds_unique ((P x).continuous (u := hit P o) (hit_limit P o))
  simpa only [hit,h,if_false,Function.comp_def] using
    (hit_limit P o x).comp (tendsto_add_atTop_nat 1)

theorem return_limit : Tendsto (byTime P o) atTop (𝓝 (returnProb P o)) :=
  (P o).continuous (u := hit P o) (hit_limit P o)

theorem return_le : returnProb P o ≤ 1 :=
  ((P o).mono (fun y => (ever_bounds P o y).2)).trans_eq ((P o).constant 1)

theorem upper {v : V → ℝ} (hv : ∀ x, 0 ≤ v x) (ho : 1 ≤ v o)
    (hh : ∀ x, x ≠ o → (P x).eval v ≤ v x) (x : V) : ever P o x ≤ v x := by
  apply le_of_tendsto (hit_limit P o x)
  apply Eventually.of_forall
  intro n
  induction n generalizing x with
  | zero =>
    rw [hit]
    split
    · subst x; exact ho
    · exact hv x
  | succ n ih =>
    rw [hit]
    split
    · subst x; exact ho
    · exact ((P x).mono ih).trans (hh _ ‹_›)

/-- A subsolution that is nonpositive outside a finite set is below
the hitting probability. At a positive maximum a lower neighbor is
also a maximizer, contradicting the choice of the lowest one. -/
theorem lower {v H : V → ℝ} (ho : v o ≤ 1)
    (hh : ∀ x, x ≠ o → v x ≤ (P x).eval v)
    (hs : ∃ S : Finset V, ∀ x, 0 < v x → x ∈ S)
    (hd : ∀ x, x ≠ o → ∃ y, H y < H x ∧ (P x).uses y)
    (z : V) : v z ≤ ever P o z := by
  classical
  by_contra! h
  obtain ⟨S,hS⟩ := hs
  let d := fun x => v x-ever P o x
  obtain ⟨w,hw,hm⟩ := exists_max_image S d
    ⟨z,hS z ((ever_bounds P o z).1.trans_lt h)⟩
  have hp : 0 < d w := (sub_pos.mpr h).trans_le
    (hm z (hS z ((ever_bounds P o z).1.trans_lt h)))
  let T := S.filter (fun y => d y = d w)
  obtain ⟨x,hx,hmin⟩ := exists_min_image T H ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have he : d x = d w := (mem_filter.mp hx).2
  have hx' : x ≠ o := by
    intro eq
    subst x
    unfold d at he hp
    rw [ever_origin] at he
    linarith only [he,hp,ho]
  obtain ⟨y,hy,hu⟩ := hd x hx'
  have bound (u : V) : v u ≤ d w + ever P o u := by
    rw [←sub_le_iff_le_add]
    by_cases hv : 0 < v u
    · exact hm u (hS _ hv)
    · linarith only [hp,not_lt.mp hv,(ever_bounds P o u).1]
  have hy' : v y < d w + ever P o y := by
    apply (bound y).lt_of_ne
    intro eq
    have hy0 : 0 < v y := by linarith only [eq,hp,(ever_bounds P o y).1]
    exact hy.not_ge (hmin y (mem_filter.mpr ⟨hS _ hy0,sub_eq_iff_eq_add.mpr eq⟩))
  have ht := (hh x hx').trans_lt (hu v (fun u => d w+ever P o u) bound hy')
  rw [Row.add,harmonic P o hx'] at ht
  change v x - ever P o x = d w at he
  linarith only [he,ht]

theorem barrier {H : V → ℝ} (ho : H o = 0)
    (hh : ∀ x, x ≠ o → (P x).eval H = H x)
    (hd : ∀ x, x ≠ o → ∃ y, H y < H x ∧ (P x).uses y)
    {r : ℝ} (hr : 0 < r) (hs : ∃ S : Finset V, ∀ x, H x < r → x ∈ S) :
    1 - (P o).eval H / r ≤ returnProb P o := by
  let v := fun x => 1 + (-r⁻¹)*H x
  have e : 1 - (P o).eval H / r = (P o).eval v := by
    unfold v
    rw [Row.affine]
    ring
  rw [e]
  apply (P o).mono
  apply lower P o (H := H) _ _ _ hd
  · unfold v; simp [ho]
  · intro x hx
    unfold v
    rw [Row.affine,hh _ hx]
  · obtain ⟨S,hS⟩ := hs
    refine ⟨S,fun x hx => hS x ?_⟩
    unfold v at hx
    field_simp at hx
    linarith

theorem barrier_upper {H : V → ℝ} (ho : H o = 0)
    (hh : ∀ x, x ≠ o → (P x).eval H = H x)
    {r : ℝ} (hr : 0 < r) (hs : ∀ x, H x ≤ r) :
    returnProb P o ≤ 1 - (P o).eval H / r := by
  let v := fun x => 1 + (-r⁻¹)*H x
  have e : 1 - (P o).eval H / r = (P o).eval v := by
    unfold v
    rw [Row.affine]
    ring
  rw [e]
  apply (P o).mono
  apply upper
  · intro x; unfold v; field_simp; linarith only [hs x]
  · unfold v; simp [ho]
  · intro x hx; unfold v; rw [Row.affine,hh _ hx]

end Hitting
end RandomWalks
