import RandomWalks.WalkMaximum
import RandomWalks.BallOverlap

open Finset Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Law

/-! Add one step at the endpoint so a first crossing always has an even
number of steps to one of the two endpoints. The largest step is taken
over the original horizon only. -/

variable {G : Type*} [Group G] (μ : Law G) (d : WordLength G)

def largestStep : List G → ℕ
  | [] => 0
  | y::l => max (d.len y) (largestStep l)

def meanStepMax (n : ℕ) : ℝ := (μ.steps n).avg (fun l => (largestStep d l:ℝ))

lemma stepMean (μ : Law G) (d : WordLength G) :
    μ.avg (fun y => (d.len y:ℝ)) = μ.drift d 1 := by rw [drift,walk_one]

lemma meanStepMax_le {B : ℕ} (hb : ∀ x ∈ μ.supp, d.len x ≤ B) (n : ℕ) :
    μ.meanStepMax d n ≤ (B:ℝ) := by
  apply avg_le
  intro l hl
  suffices largestStep d l ≤ B by exact_mod_cast this
  induction n generalizing l with
  | zero =>
    rw [steps] at hl
    obtain ⟨_,_,rfl⟩ := in_image hl
    exact Nat.zero_le _
  | succ n ih =>
    rw [steps] at hl
    obtain ⟨⟨y,l⟩,hm,rfl⟩ := in_image hl
    obtain ⟨hy,hl⟩ := mem_product.mp hm
    exact max_le (hb y hy) (ih l hl)

lemma first_step_le (n : ℕ) (hn : 0 < n) :
    μ.drift d 1 ≤ μ.meanStepMax d n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [←stepMean,meanStepMax,steps_succ]
    apply avg_mono
    intro y _
    apply le_avg
    intro l _
    exact_mod_cast (show d.len y ≤ largestStep d (y::l) from le_max_left _ _)

/-- Membership of a crossed level in the shell determined by two final
distances u,v, a bound J on overshoot and remaining displacement at most L. -/
def endShell (J L R u v : ℕ) : ℝ :=
  if R < max u v + L ∧ min u v ≤ R+J+L then 1 else 0

lemma sum_endShell (J L u v N : ℕ) :
    ∑ R ∈ range N, endShell J L R u v ≤
      ((2*L+J+(max u v - min u v) : ℕ):ℝ) := by
  let S := (range N).filter (fun R => R < max u v + L ∧ min u v ≤ R+J+L)
  have he : ∑ R ∈ range N, endShell J L R u v = (S.card : ℝ) := by
    unfold endShell
    rw [← sum_filter]
    simp [S]
  rw [he]
  have hS : S ⊆ Ico (min u v-(J+L)) (max u v+L) := by
    intro R h
    have := (mem_filter.mp h).2
    rw [mem_Ico]
    omega
  have hc := card_le_card hS
  rw [Nat.card_Ico] at hc
  exact_mod_cast (show S.card ≤ 2*L+J+(max u v-min u v) by omega)

def pathShell (L R h : ℕ) (x : G) (l : List G) (y : G) :=
  endShell (max h (largestStep d l)) L R (d.len (x*l.prod)) (d.len (x*l.prod*y))

lemma sum_pathShell (L N : ℕ) (l : List G) (y : G) :
    ∑ R ∈ range N, pathShell d L R 0 1 l y ≤
      2*(L:ℝ)+largestStep d l + d.len y := by
  simp only [pathShell,one_mul,zero_le,Nat.max_eq_right]
  refine (sum_endShell _ _ _ _ _).trans ?_
  have hu := d.mul l.prod y
  have hv := d.mul (l.prod*y) y⁻¹
  rw [mul_inv_cancel_right,d.inv] at hv
  exact_mod_cast (show 2*L+largestStep d l+
    (max (d.len l.prod) (d.len (l.prod*y)) - min (d.len l.prod) (d.len (l.prod*y))) ≤
      2*L+largestStep d l+d.len y by omega)

lemma pathShell_step (L R h : ℕ) (x z : G) (l : List G) (y : G) :
    pathShell d L R h x (z::l) y =
    pathShell d L R (max h (d.len z)) (x*z) l y := by
  simp only [pathShell,largestStep,List.prod_cons,max_assoc,mul_assoc]

lemma pathShell_event {L R h : ℕ} {x : G}
    (hl : R < d.len x) (hu : d.len x ≤ R+h) (l : List G) (y : G)
    (z : G) (hz : z = l.prod ∨ z = l.prod*y) :
    (if d.len z ≤ L then 1 else 0) ≤ pathShell d L R h x l y := by
  have hm := d.mul x z
  have hm' := d.mul (x*z) z⁻¹
  rw [mul_inv_cancel_right,d.inv] at hm'
  unfold pathShell endShell
  rcases hz with rfl | rfl <;> simp only [mul_assoc] at * <;>
    split_ifs <;> first | omega | norm_num

lemma endpoint_pair (n : ℕ) (f : G → G → ℝ) :
    ((μ.steps n).tensor μ).avg (fun p => f p.1.prod p.2) =
      (μ.walk n).avg (fun z => μ.avg (f z)) := by
  rw [tensor_avg]
  exact μ.steps_walk _ (fun z => μ.avg (f z))

variable {μ d} {R h n m L : ℕ}

lemma shell_after (hp : ∀ j, 2*j ≤ m → μ.ballProb d m L ≤ μ.ballProb d (2*j) (2*L))
    (hn : n ≤ m) {x : G} (hl : R < d.len x) (hu : d.len x ≤ R+h)
    (he : n < m ∨ n%2=0) :
    μ.ballProb d m L ≤
      ((μ.steps n).tensor μ).avg (fun p => pathShell d (2*L) R h x p.1 p.2) := by
  by_cases hpar : n%2=0
  · have h0 := hp (n/2) (by omega)
    rw [show 2*(n/2)=n by omega] at h0
    unfold ballProb at h0 ⊢
    refine h0.trans ?_
    rw [←steps_walk,tensor_avg]
    apply avg_mono
    intro l _
    apply le_avg
    intro y _
    exact pathShell_event d hl hu l y _ (Or.inl rfl)
  · have h0 := hp ((n+1)/2) (by omega)
    rw [show 2*((n+1)/2)=n+1 by omega] at h0
    unfold ballProb at h0 ⊢
    rw [blocks,walk_one,prod_avg] at h0
    refine h0.trans ?_
    rw [←endpoint_pair μ n (fun z y => if d.len (z*y) ≤ 2*L then 1 else 0)]
    apply avg_mono
    intro p _
    exact pathShell_event d hl hu p.1 p.2 _ (Or.inr rfl)

theorem Symmetric.shell_at_crossing (hμ : μ.Symmetric) (hn : n ≤ m)
    {x : G} (hu : d.len x ≤ R+h) (he : R < d.len x → n < m ∨ n%2=0) (r : ℕ) :
    μ.ballProb d m r * μ.cross d x n R ≤
      ((μ.steps n).tensor μ).avg (fun p => pathShell d (2*r) R h x p.1 p.2) := by
  have hp : ∀ j, 2*j ≤ m → μ.ballProb d m r ≤ μ.ballProb d (2*j) (2*r) := by
    intro j hj
    have ht := hμ.even_ball d j (m-2*j) r
    rw [show j+(m-2*j+j) = m by omega] at ht
    exact ht
  induction n generalizing h x with
  | zero =>
    rcases lt_or_ge R (d.len x) with hl|hl
    · rw [cross_reached _ _ hl,mul_one]
      exact shell_after hp hn hl hu (he hl)
    · rw [cross_zero _ _ hl,mul_zero]
      apply le_avg
      intro p _
      unfold pathShell endShell
      split <;> simp
  | succ n ih =>
    rcases lt_or_ge R (d.len x) with hl|hl
    · rw [cross_reached _ _ hl,mul_one]
      exact shell_after hp hn hl hu (he hl)
    · rw [cross_succ _ _ hl,←avg_smul,tensor_avg,steps_succ]
      apply avg_mono
      intro z _
      have hz := d.mul x z
      have ht := ih (h := max h (d.len z)) (x := x*z) (by omega) (by omega)
        (fun _ => Or.inl (by omega))
      simpa only [tensor_avg,pathShell_step] using ht

end RandomWalks.Law
