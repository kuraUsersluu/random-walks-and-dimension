import RandomWalks.PosteriorStep

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

/-- Each term uses only the unobserved suffix of the word.
The recursion removes the known past from its endpoint. -/
def score (s : ℕ → G → G → ℝ) : ℕ → List G → ℝ
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, x::p => log (s n x (x*p.prod)) + score s n p

variable {s r : ℕ → G → G → ℝ}

/-- Iterate the conditional inequality backwards. A nonnegative
function of the endpoint can be retained at every step. -/
lemma score_test (hs : ∀ t, Fair μ (μ.walk t) (s t) (r t)) (n : ℕ)
    (F : G → ℝ) (hp : ∀ z ∈ (μ.walk n).supp, 0 ≤ F z) :
    μ.pathAvg n (fun p => exp (score s n p - score r n p)*F p.prod) ≤
      (μ.walk n).avg F := by
  induction n generalizing F with
  | zero => simp [pathAvg,score,walk,unit_avg]
  | succ n ih =>
    rw [pathAvg,walk]
    apply le_trans _ (fair_test μ (μ.walk n) (hs n) F hp)
    refine μ.avg_mono fun x hx => ?_
    let H := fun z => exp (log (s n x (x*z)) - log (r n x (x*z))) * F (x*z)
    have hh (z : G) (hz : z ∈ (μ.walk n).supp) : 0 ≤ H z :=
      mul_nonneg (exp_pos _).le (hp _ (μ.pair_mem _ hx hz))
    refine le_trans (le_of_eq (path_congr μ ?_)) (ih H hh)
    intro p _
    rw [score,score,List.prod_cons, add_sub_add_comm,exp_add]
    unfold H
    ring

lemma score_bound (hs : ∀ t, Fair μ (μ.walk t) (s t) (r t)) (n : ℕ) :
    μ.pathAvg n (fun p => exp (score s n p - score r n p)) ≤ 1 := by
  simpa only [mul_one,avg_const] using score_test μ hs n (fun _ => 1) (fun _ _ => zero_le_one)

def observed (f : G → Y) (n : ℕ) (x : G) := likelihood μ f (μ.walk n) (f x)

def full (n : ℕ) := μ.ratio (μ.walk n)

lemma full_cost {n : ℕ} {p : List G} (hp : Valid μ n p) :
    score (full μ) n p = (μ.walk n).info p.prod := by
  induction p generalizing n with
  | nil =>
    obtain rfl : 0 = n := hp.1
    simp [score,walk,info,unit]
  | cons x p ih =>
    cases n with
    | zero => simp [Valid] at hp
    | succ n =>
      obtain ⟨hx,hp⟩ := cons_valid.mp hp
      rw [score,List.prod_cons,ih hp,walk,full,ratio,inv_mul_cancel_left]
      rw [log_div ((μ.walk n).pos _ hp.endpoint).ne'
        ((μ.prod (μ.walk n)).pos _ (μ.pair_mem _ hx hp.endpoint)).ne']
      unfold info
      ring

variable (f : G → Y)

theorem likelihood_cost (n : ℕ) :
    μ.pathAvg n (fun p => exp (score (observed μ f) n p - (μ.walk n).info p.prod)) ≤ 1 := by
  have ht (t : ℕ) : Fair μ (μ.walk t) (observed μ f t) (full μ t) :=
    fair_full μ _ _ (fun _ hx _ hy => likelihood_pos μ f _ hx hy)
      (likelihood_total μ f _) (fun _ _ => likelihood_nonneg _ _ _ _ _)
  refine le_trans (le_of_eq (path_congr μ ?_)) (score_bound μ ht n)
  intro p hp
  rw [full_cost μ hp]

def shifted (m : ℕ) (z : G) (t : ℕ) (x y : G) := observed μ f (t+m) x (y*z)

lemma shifted_fair {m : ℕ} {z : G} (hz : z ∈ (μ.walk m).supp) (t : ℕ) :
    Fair μ (μ.walk t) (shifted μ f m z t) (observed μ f t) := by
  refine fair_coarse μ (μ.walk t) f
    (fun a y => likelihood μ f (μ.walk (t+m)) a (y*z)) ?_
    (fun u => likelihood_total μ f _ (u*z)) (fun _ _ => likelihood_nonneg _ _ _ _ _)
  intro x hx y hy
  change 0 < likelihood μ f (μ.walk (t+m)) (f x) (x*y*z)
  rw [mul_assoc,blocks]
  exact likelihood_pos μ f _ hx ((μ.walk t).pair_mem _ hy hz)

lemma split_score {n : ℕ} {p : List G} (hp : Valid μ n p) (m : ℕ) (q : List G) :
    score (observed μ f) (n+m) (p++q) =
      score (shifted μ f m q.prod) n p + score (observed μ f) m q := by
  induction p generalizing n with
  | nil =>
    obtain rfl : 0 = n := hp.1
    simp [score]
  | cons x p ih =>
    cases n with
    | zero => simp [Valid] at hp
    | succ n =>
      rw [Nat.succ_add,List.cons_append,score,score,ih (cons_valid.mp hp).2,
        List.prod_append,←mul_assoc,←add_assoc]
      rfl

theorem likelihood_blocks (n m : ℕ) :
    μ.pathAvg n (fun p => μ.pathAvg m (fun q =>
      exp (score (observed μ f) (n+m) (p++q) -
        (score (observed μ f) n p + score (observed μ f) m q)))) ≤ 1 := by
  rw [path_comm μ n m (fun p q =>
      exp (score (observed μ f) (n+m) (p++q) -
        (score (observed μ f) n p + score (observed μ f) m q)))]
  apply path_le
  intro q hq
  refine le_trans (le_of_eq (path_congr μ ?_)) (score_bound μ (shifted_fair μ f hq.endpoint) n)
  intro p hp
  rw [split_score μ f hp,add_sub_add_right_eq_sub]

end RandomWalks.Law.Observation
