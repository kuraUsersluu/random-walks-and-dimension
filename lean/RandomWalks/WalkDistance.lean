import RandomWalks.LazyReturn

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! A finite generating word length. The final axiom supplies a shortest first letter. -/

structure WordLength (G : Type*) [Group G] where
  len : G → ℕ
  zero : ∀ x, len x = 0 ↔ x = 1
  inv : ∀ x, len x⁻¹ = len x
  mul : ∀ x y, len (x*y) ≤ len x + len y
  finite : Set.Finite {x | len x = 1}
  step : ∀ x, x ≠ 1 → ∃ u v, len u = 1 ∧ len v < len x ∧ u*v = x

namespace WordLength
variable {G H : Type*} [Group G] [Group H] (d : WordLength G) (e : WordLength H)

lemma at_one : d.len 1 = 0 := (d.zero _).mpr rfl

/-- The sum metric on a direct product. -/
def pair : WordLength (G × H) where
  len x := d.len x.1 + e.len x.2
  zero := by
    rintro ⟨x,y⟩
    simp [d.zero,e.zero,Prod.ext_iff]
  inv := by
    rintro ⟨x,y⟩
    exact congrArg₂ Nat.add (d.inv x) (e.inv y)
  mul := by
    rintro ⟨x,y⟩ ⟨u,v⟩
    change d.len (x*u)+e.len (y*v) ≤ d.len x + e.len y + (d.len u + e.len v)
    have := d.mul x u
    have := e.mul y v
    omega
  finite := by
    apply Set.Finite.subset
      ((d.finite.image (fun x => (x,(1:H)))).union
        (e.finite.image (fun y => ((1:G),y))))
    rintro ⟨x,y⟩ (h : d.len x + e.len y = 1)
    by_cases hx : d.len x = 0
    · right
      rw [(d.zero _).mp hx]
      exact ⟨y,show e.len y = 1 by omega,rfl⟩
    · left
      rw [(e.zero _).mp (show e.len y = 0 by omega)]
      exact ⟨x,show d.len x = 1 by omega,rfl⟩
  step := by
    rintro ⟨x,y⟩ h
    by_cases hx : x = 1
    · subst x
      obtain ⟨u,v,hu,hv,he⟩ := e.step y (by rintro rfl; exact h rfl)
      refine ⟨(1,u),(1,v),?_,?_,?_⟩
      · simp [d.at_one,hu]
      · simpa only [Nat.add_lt_add_iff_left] using hv
      · exact Prod.ext (one_mul _) he
    · obtain ⟨u,v,hu,hv,he⟩ := d.step x hx
      refine ⟨(u,1),(v,y),?_,?_,?_⟩
      · simp [e.at_one,hu]
      · exact Nat.add_lt_add_right hv _
      · exact Prod.ext he (one_mul _)

/-- The word length for all nonidentity elements in a finite group. -/
def bounded (G : Type*) [Group G] [Finite G] : WordLength G where
  len x := if x = 1 then 0 else 1
  zero := by simp
  inv := by intro x; simp
  mul := by
    intro x y
    by_cases hx : x = 1
    · simp [hx]
    · simp only [if_neg hx]; split <;> omega
  finite := Set.toFinite _
  step := by
    intro x hx
    exact ⟨x,1,by simp [hx],by simp [hx],mul_one _⟩

lemma bounded_le [Finite H] (y : H) : (bounded H).len y ≤ 1 := by
  simp [bounded]; split <;> omega

lemma compare (b : WordLength G) : ∃ C : ℕ, ∀ x, d.len x ≤ C * b.len x := by
  obtain ⟨C,hC⟩ := (b.finite.image d.len).bddAbove
  refine ⟨C,fun x => ?_⟩
  induction x using WellFounded.induction (measure b.len).wf with
  | h x ih =>
    by_cases hx : x = 1
    · simp [hx, d.at_one]
    obtain ⟨u,v,hu,hv,he⟩ := b.step _ hx
    have hc : d.len u ≤ C := hC (Set.mem_image_of_mem _ hu)
    calc
      _ = d.len (u*v) := by rw [he]
      _ ≤ d.len u + d.len v := d.mul _ _
      _ ≤ C + C * b.len v := Nat.add_le_add hc (ih v hv)
      _ = C * (b.len v + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv

end WordLength
namespace Law

variable {G : Type*} [Group G] (μ : Law G)

def drift (d : WordLength G) (n : ℕ) := (μ.walk n).avg (fun x => (d.len x : ℝ))

lemma drift_nn (d : WordLength G) (n : ℕ) : 0 ≤ μ.drift d n :=
  (μ.walk n).le_avg (by intros; positivity)

lemma drift_subadd (d : WordLength G) (m n : ℕ) :
    μ.drift d (m+n) ≤ μ.drift d m + μ.drift d n := by
  unfold drift
  rw [blocks,prod_avg]
  calc
    _ ≤ (μ.walk m).avg (fun x => (μ.walk n).avg (fun y =>
        (d.len x:ℝ)+(d.len y:ℝ))) :=
      avg_mono _ fun x _ => avg_mono _ fun y _ => by exact_mod_cast d.mul x y
    _ = _ := by simp only [avg_add,avg_const]

lemma drift_compare (d b : WordLength G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, μ.drift d n ≤ C * μ.drift b n := by
  obtain ⟨C,h⟩ := d.compare b
  refine ⟨C+1,by positivity,fun n => ?_⟩
  unfold drift
  rw [←avg_smul]
  apply avg_mono
  intro x _
  exact_mod_cast (h x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma lazy_drift (d : WordLength G) (n : ℕ) :
    μ.lazyStep.drift d n = (clock n).avg (μ.drift d) :=
  μ.lazy_time _ _

lemma lazy_drift_lower (d : WordLength G) (n : ℕ) :
    μ.drift d n ≤ 2 * μ.lazyStep.drift d n := by
  rw [μ.lazy_drift]
  exact clock_subadd (μ.drift_subadd d) n

end Law

end RandomWalks
