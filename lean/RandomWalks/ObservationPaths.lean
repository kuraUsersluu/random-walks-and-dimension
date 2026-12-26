import RandomWalks.HarmonicLaw
import RandomWalks.LawImage

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

omit [Group G] in
def Valid (n : ℕ) (p : List G) : Prop :=
  p.length = n ∧ ∀ x ∈ p, x ∈ μ.supp

variable {μ} {p q : List G} {m n : ℕ} {x : G}

omit [Group G] in
lemma nil_valid : Valid μ 0 [] := by simp [Valid]

omit [Group G] in
lemma cons_valid : Valid μ (n+1) (x::p) ↔ x ∈ μ.supp ∧ Valid μ n p := by
  simp [Valid,and_left_comm]

omit [Group G] in
lemma Valid.append (hp : Valid μ m p) (hq : Valid μ n q) : Valid μ (m+n) (p++q) := by
  refine ⟨by rw [List.length_append,hp.1,hq.1],?_⟩
  intro y hy
  exact (List.mem_append.mp hy).elim (hp.2 y) (hq.2 y)

lemma Valid.endpoint (h : Valid μ n p) : p.prod ∈ (μ.walk n).supp := by
  induction p generalizing n with
  | nil =>
    obtain rfl : 0 = n := h.1
    simp [walk,unit]
  | cons x p ih =>
    cases n with
    | zero => simp [Valid] at h
    | succ n =>
      obtain ⟨hx,hp⟩ := cons_valid.mp h
      rw [walk,List.prod_cons]
      exact μ.pair_mem _ hx (ih hp)

omit [Group G]
variable (μ)
variable {F H : List G → ℝ}

lemma path_mono (h : ∀ p, Valid μ n p → F p ≤ H p) :
    μ.pathAvg n F ≤ μ.pathAvg n H := by
  induction n generalizing F H with
  | zero => exact h _ nil_valid
  | succ n ih =>
    rw [pathAvg,pathAvg]
    exact μ.avg_mono fun x hx => ih fun p hp => h _ (cons_valid.mpr ⟨hx,hp⟩)

lemma path_congr (h : ∀ p, Valid μ n p → F p = H p) :
    μ.pathAvg n F = μ.pathAvg n H :=
  le_antisymm (path_mono μ fun p hp => (h p hp).le) (path_mono μ fun p hp => (h p hp).ge)

lemma path_const (n : ℕ) (a : ℝ) : μ.pathAvg n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pathAvg]; simp only [ih,avg_const]

lemma path_le {a : ℝ} (h : ∀ p, Valid μ n p → F p ≤ a) : μ.pathAvg n F ≤ a :=
  (path_mono μ (H := fun _ => a) h).trans_eq (path_const μ n a)

lemma le_path {a : ℝ} (h : ∀ p, Valid μ n p → a ≤ F p) : a ≤ μ.pathAvg n F :=
  (path_const μ n a).symm.le.trans (path_mono μ h)

lemma path_add (n : ℕ) (F H : List G → ℝ) :
    μ.pathAvg n (fun p => F p + H p) = μ.pathAvg n F + μ.pathAvg n H := by
  induction n generalizing F H with
  | zero => rfl
  | succ n ih =>
    rw [pathAvg,pathAvg,pathAvg,←avg_add]
    exact μ.avg_congr fun x _ => ih (fun p => F (x::p)) (fun p => H (x::p))

lemma path_sub (n : ℕ) (F H : List G → ℝ) :
    μ.pathAvg n (fun p => F p - H p) = μ.pathAvg n F - μ.pathAvg n H := by
  induction n generalizing F H with
  | zero => rfl
  | succ n ih =>
    rw [pathAvg,pathAvg,pathAvg,←avg_sub]
    exact μ.avg_congr fun x _ => ih (fun p => F (x::p)) (fun p => H (x::p))

lemma path_smul (n : ℕ) (a : ℝ) (F : List G → ℝ) :
    μ.pathAvg n (fun p => a * F p) = a * μ.pathAvg n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [pathAvg,pathAvg,←avg_smul]
    exact μ.avg_congr fun x _ => ih (fun p => F (x::p))

lemma path_mul (n : ℕ) (F : List G → ℝ) (a : ℝ) :
    μ.pathAvg n (fun p => F p * a) = μ.pathAvg n F * a := by
  simp only [mul_comm _ a,path_smul]

lemma path_div (n : ℕ) (F : List G → ℝ) (a : ℝ) :
    μ.pathAvg n (fun p => F p / a) = μ.pathAvg n F / a := by
  simp only [div_eq_mul_inv,path_mul]

lemma path_append (m n : ℕ) (F : List G → ℝ) :
    μ.pathAvg (m+n) F = μ.pathAvg m (fun p => μ.pathAvg n (fun q => F (p++q))) := by
  induction m generalizing F with
  | zero => simp [pathAvg]
  | succ m ih =>
    rw [Nat.succ_add,pathAvg,pathAvg]
    exact μ.avg_congr fun x _ => ih (fun p => F (x::p))

lemma path_comm (m n : ℕ) (F : List G → List G → ℝ) :
    μ.pathAvg m (fun p => μ.pathAvg n (F p)) =
    μ.pathAvg n (fun q => μ.pathAvg m (fun p => F p q)) := by
  induction m generalizing n F with
  | zero => rfl
  | succ m ih =>
    have he (n : ℕ) (H : G → List G → ℝ) :
        μ.avg (fun x => μ.pathAvg n (H x)) = μ.pathAvg n (fun p => μ.avg (fun x => H x p)) := by
      induction n generalizing H with
      | zero => rfl
      | succ n ie =>
        simp only [pathAvg]
        rw [μ.avg_comm μ (fun x y => μ.pathAvg n (fun p => H x (y::p)))]
        exact μ.avg_congr fun y _ => ie (fun x p => H x (y::p))
    simp only [pathAvg]
    rw [←he n (fun x q => μ.pathAvg m (fun p => F (x::p) q))]
    exact μ.avg_congr fun x _ => ih n (fun p => F (x::p))

end RandomWalks.Law.Observation
