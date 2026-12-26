import RandomWalks.CyclicTags
import RandomWalks.LawWeights

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Weights

/-! The lifted generators and their uniform law. -/

open Tags
variable {G : Type*} {μ : Law G} {D : ℕ}
variable (w : Weights μ D)

def generators := (μ.supp ×ˢ (univ : Finset (Tags D))).filter
  fun p => p.2 ∈ row D (w.count p.1)

lemma mem_generators (g : G) (x : Tags D) :
    (g,x) ∈ w.generators ↔ x ∈ row D (w.count g) := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  have hc : 0 < w.count g := by
    have hi := card_pos.mpr (show (row D (w.count g)).Nonempty from ⟨_,h⟩)
    rw [row_card (w.bound _)] at hi
    omega
  exact mem_filter.mpr ⟨mem_product.mpr ⟨w.count_support hc,mem_univ _⟩,h⟩

lemma mass_per_row (g : G) :
    (∑ x : Tags D, if x ∈ row D (w.count g) then (1:ℝ)/(2*D) else 0) = μ.w g := by
  have he : (univ : Finset (Tags D)).filter (fun x => x ∈ row D (w.count g)) = row D (w.count g) := by
    ext
    simp
  have hd := w.pos
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,row_card (w.bound _),Nat.cast_mul,Nat.cast_ofNat,
      w.mass]
  field_simp

lemma total : (∑ _ ∈ w.generators, (1:ℝ)/(2*D)) = 1 := by
  rw [generators,sum_filter,sum_product]
  refine Eq.trans ?_ μ.total
  exact sum_congr rfl fun g _ => w.mass_per_row g

lemma size : w.generators.card = 2*D := by
  have h := w.total
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_eq_iff (by have := w.pos; positivity),
    one_mul] at h
  exact_mod_cast h

def lifted : Law (G × Tags D) where
  supp := w.generators
  w x := if x ∈ w.generators then 1/(2*D) else 0
  pos _ h := by rw [if_pos h]; have := w.pos; positivity
  off _ h := if_neg h
  total := (sum_congr rfl (fun _ h => if_pos h)).trans w.total

lemma mem_lift (g : G) (x : Tags D) :
    (g,x) ∈ w.lifted.supp ↔ x ∈ row D (w.count g) := w.mem_generators g x

lemma lifted_first : w.lifted.first = μ := by
  apply mass_ext
  intro f
  have he (g : G) : w.lifted.first.w g = μ.w g := by
    rw [first_mass]
    refine Eq.trans ?_ (w.mass_per_row g)
    exact sum_congr rfl fun x _ => by simp only [lifted,w.mem_generators]
  have hs : w.lifted.first.supp = μ.supp := Finset.ext (fun x => by rw [mem,he,mem])
  simp only [avg,he,hs]

lemma lifted_symm [Group G] (h : μ.Symmetric) : w.lifted.Symmetric := by
  rintro ⟨g,t⟩
  change (if (g⁻¹,t⁻¹) ∈ w.generators then (1:ℝ)/(2*D) else 0) =
    (if (g,t) ∈ w.generators then (1:ℝ)/(2*D) else 0)
  have he : t⁻¹ ∈ row D (w.count g) ↔ t ∈ row D (w.count g) :=
    ⟨fun ht => by simpa only [inv_inv] using row_inv ht, row_inv⟩
  simp only [w.mem_generators,w.inv_eq h,he]

lemma no_loop [Group G] : (1:G × Tags D) ∉ w.lifted.supp :=
  fun h => one_not_mem (w.bound 1) ((w.mem_lift 1 1).mp h)

variable [Group G]

lemma shift_reach (h : 2 ≤ w.count 1) (t : Tags D) :
    ∃ n, ((1:G),t) ∈ (w.lifted.walk n).supp := by
  obtain ⟨i,rfl⟩ := point_full t
  have hm := (w.mem_lift 1 (point D 1)).mpr ((first_two h).1)
  refine ⟨i,?_⟩
  induction i with
  | zero => rw [point_zero]; exact one_reach _
  | succ n ih =>
    have h' : ((1:G),point D 1) ∈ (w.lifted.walk 1).supp := by rwa [walk_one]
    have h'' := reach_mul ih h'
    simpa only [point_add, Prod.mk_mul_mk,one_mul] using h''

lemma lifted_generates (g : μ.Generates) (h : 2 ≤ w.count 1) : w.lifted.Generates := by
  have he (a : G) (ha : a ∈ μ.supp) :
      ∃ n, (a,(1:Tags D)) ∈ (w.lifted.walk n).supp := by
    have ht : (a,point D 1) ∈ w.lifted.supp :=
      (w.mem_lift _ _).mpr (row_mem (D := D) (i := 0) true (w.count_pos ha))
    obtain ⟨n,hn⟩ := sub_reach ht
    obtain ⟨m,hm⟩ := w.shift_reach h (point D 1)⁻¹
    exact ⟨n+m,by simpa only [Prod.mk_mul_mk,mul_one,mul_inv_cancel] using reach_mul hn hm⟩
  have hb (y : G) : ∃ n, (y,(1:Tags D)) ∈ (w.lifted.walk n).supp := by
    refine gen_induction g (P := fun x => ∃ n, (x,(1:Tags D)) ∈ (w.lifted.walk n).supp)
      ⟨0,one_reach _⟩ ?_ y
    rintro x hx z ⟨m,hm⟩
    obtain ⟨n,hn⟩ := he x hx
    exact ⟨n+m,by simpa only [Prod.mk_mul_mk,one_mul] using reach_mul hn hm⟩
  rintro ⟨y,t⟩
  obtain ⟨n,hn⟩ := hb y
  obtain ⟨m,hm⟩ := w.shift_reach h t
  exact ⟨n+m,by simpa only [Prod.mk_mul_mk,mul_one,one_mul] using reach_mul hn hm⟩

lemma triangle (h : 2 ≤ w.count 1) :
    (1:G × Tags D) ∈ (w.lifted.walk 3).supp := by
  have h1 : ((1:G),point D 1) ∈ (w.lifted.walk 1).supp := by
    rw [walk_one,mem_lift]
    exact (first_two h).1
  have h2 : ((1:G),(point D 2)⁻¹) ∈ (w.lifted.walk 1).supp := by
    rw [walk_one,mem_lift]
    exact row_inv (first_two h).2
  have h3 := reach_mul (reach_mul h1 h1) h2
  have hp : point D 1 * point D 1 = point D 2 := (point_add 1 1).symm
  simpa only [Prod.mk_mul_mk,one_mul,hp,mul_inv_cancel] using h3

theorem simple (hs : μ.Symmetric) (hg : μ.Generates) (h : 2 ≤ w.count 1) :
    w.lifted.Simple (2*D) where
  symm := w.lifted_symm hs
  gen := w.lifted_generates hg h
  no_loop := w.no_loop
  triangle := w.triangle h
  size := w.size
  uniform x hx := by
    have h' : x ∈ w.generators := hx
    simp only [lifted,h',ite_true,Nat.cast_mul,Nat.cast_ofNat]

end RandomWalks.Law.Weights
