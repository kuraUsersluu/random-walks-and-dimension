import RandomWalks.PosteriorScore

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks.Law.Observation
variable {G Y : Type*} [Group G] (μ : Law G)

variable (f : G → Y) (ν : Law G)

/-- Shannon information of an observation of the first factor.
The posterior is a law on the image of f whenever the endpoint
has positive probability. -/
def information := (μ.image f).entropy -
  (μ.prod ν).avg (fun z => ∑ a ∈ (μ.image f).supp, post μ f ν a z * (-log (post μ f ν a z)))

lemma information_eq :
    information μ f ν =
      μ.avg (fun x => ν.avg (fun y => log (likelihood μ f ν (f x) (x*y)))) := by
  unfold information entropy
  rw [posterior_identity μ f ν (fun a z => -log (post μ f ν a z)),image_avg,←avg_sub]
  apply avg_congr
  intro x hx
  rw [←ν.avg_const ((μ.image f).info (f x)),←avg_sub]
  apply avg_congr
  intro y hy
  rw [likelihood,log_div (post_pos μ f ν hx hy).ne'
      ((μ.image f).pos _ (mem_image_of_mem f hx)).ne']
  unfold info
  ring

def I (n : ℕ) := information μ f (μ.walk n)

lemma I_eq (n : ℕ) :
    I μ f n = μ.avg (fun x => (μ.walk n).avg (fun y => log (observed μ f n x (x*y)))) :=
  information_eq _ _ _

lemma I_anti : Antitone (I μ f) := by
  intro t n h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [I_eq,I_eq,blocks]
  simp only [prod_avg]
  rw [show μ.avg (fun x => (μ.walk t).avg (fun y =>
      (μ.walk m).avg (fun z => log (observed μ f (t+m) x (x*(y*z)))))) =
        (μ.walk m).avg (fun z => μ.avg (fun x =>
          (μ.walk t).avg (fun y => log (shifted μ f m z t x (x*y))))) by
        rw [(μ.walk m).avg_comm μ (fun z x =>
          (μ.walk t).avg (fun y => log (shifted μ f m z t x (x*y))))]
        apply avg_congr
        intro x _
        rw [(μ.walk m).avg_comm (μ.walk t) (fun z y => log (shifted μ f m z t x (x*y)))]
        simp only [shifted,mul_assoc]]
  apply avg_le
  intro z hz
  exact fair_log μ (μ.walk t) (shifted_fair μ f hz t)

lemma I_nonneg (n : ℕ) : 0 ≤ I μ f n := by
  have h := fair_coarse μ (μ.walk n) f (fun _ _ => 1) (fun _ _ _ _ => one_pos)
    (fun _ => (μ.avg_const _).le) (fun _ _ => zero_le_one)
  rw [I_eq]
  simpa only [log_one,avg_const,observed] using fair_log μ (μ.walk n) h

lemma score_mean (n : ℕ) :
    μ.pathAvg n (score (observed μ f) n) = ∑ i ∈ range n, I μ f i := by
  induction n with
  | zero => simp [pathAvg,score]
  | succ n ih =>
    rw [sum_range_succ,pathAvg,I_eq,←ih,add_comm (μ.pathAvg n (score (observed μ f) n))]
    have he (x : G) : μ.pathAvg n (fun p => score (observed μ f) (n+1) (x::p)) =
        (μ.walk n).avg (fun y => log (observed μ f n x (x*y))) +
        μ.pathAvg n (score (observed μ f) n) := by
      simp only [score,path_add]
      exact congrArg (· + _) (μ.path_product n (fun y => log (observed μ f n x (x*y))))
    simp only [he,avg_add,avg_const]

lemma score_le {b : ℝ} (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    {n : ℕ} {p : List G} (hp : Valid μ n p) :
    score (observed μ f) n p ≤ n*b := by
  induction p generalizing n with
  | nil =>
    obtain rfl : 0 = n := hp.1
    simp [score]
  | cons x p ih =>
    cases n with
    | zero => simp [Valid] at hp
    | succ n =>
      obtain ⟨hx,hp⟩ := cons_valid.mp hp
      have h := hb (f x) (mem_image_of_mem f hx)
      unfold info at h
      have ht := log_nonpos (post_pos μ f _ hx hp.endpoint).le
        (post_le_one μ f (μ.walk n) (f x) (x*p.prod))
      rw [score,observed,likelihood,log_div (post_pos μ f _ hx hp.endpoint).ne'
          ((μ.image f).pos _ (mem_image_of_mem f hx)).ne',Nat.cast_succ]
      linarith [ih hp]

def Z (n : ℕ) (p : List G) := score (observed μ f) n p / n

theorem mean_Z (n : ℕ) :
    μ.pathAvg n (Z μ f n) = (∑ i ∈ range n, I μ f i)/n := by
  unfold Z
  rw [path_div,score_mean]

lemma Z_le {b : ℝ} (hb : ∀ a ∈ (μ.image f).supp, (μ.image f).info a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {p : List G} (hp : Valid μ n p) : Z μ f n p ≤ b := by
  rw [Z,div_le_iff₀ (by positivity),mul_comm]
  exact score_le μ f hb hp

end RandomWalks.Law.Observation
