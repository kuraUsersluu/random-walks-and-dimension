import RandomWalks.GainTests

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks.Law
variable {G : Type*} [Group G] (μ : Law G)

/-- Expectation of a function of an ordered list of independent
increments. The recursion starts with a fresh first increment. -/
def pathAvg : ℕ → (List G → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => μ.avg (fun x => pathAvg n (fun p => f (x::p)))

lemma path_product (k : ℕ) (f : G → ℝ) :
    μ.pathAvg k (fun p => f p.prod) = (μ.walk k).avg f := by
  induction k generalizing f with
  | zero => rw [pathAvg,List.prod_nil,walk,unit_avg]
  | succ k ih =>
    rw [pathAvg,walk,prod_avg]
    apply avg_congr
    intro x _
    simp only [List.prod_cons]
    exact ih (fun y => f (x*y))

/-- Density of the conditional prefix law, on the event of endpoint z
after k+n increments, relative to the original k-fold product. -/
def posterior (k n : ℕ) (z : G) (p : List G) :=
  (μ.walk n).w (p.prod⁻¹*z)/(μ.walk (k+n)).w z

theorem normalizes {k n : ℕ} {z : G} (hz : z ∈ (μ.walk (k+n)).supp) :
    μ.pathAvg k (μ.posterior k n z) = 1 := by
  unfold posterior
  rw [μ.path_product k (fun x => (μ.walk n).w (x⁻¹*z)/(μ.walk (k+n)).w z),
    avg_div,←prod_w,←blocks,div_self ((μ.walk _).pos _ hz).ne']

theorem bayes (k n : ℕ) (z : G) (f : List G → ℝ) :
    (μ.walk (k+n)).w z * μ.pathAvg k (fun p => μ.posterior k n z p * f p) =
      μ.pathAvg k (fun p => (μ.walk n).w (p.prod⁻¹*z) * f p) := by
  have pull (a : ℝ) (j : ℕ) (g : List G → ℝ) :
      μ.pathAvg j (fun p => a * g p) = a * μ.pathAvg j g := by
    induction j generalizing g with
    | zero => rfl
    | succ j ih =>
      rw [pathAvg,pathAvg,←avg_smul]
      exact μ.avg_congr fun x _ => ih (fun p => g (x::p))
  have factors (j : ℕ) (a : G) (ha : a ∉ (μ.walk (j+n)).supp) (g : List G → ℝ) :
      μ.pathAvg j (fun p => (μ.walk n).w (p.prod⁻¹*a)*g p) = 0 := by
    induction j generalizing a g with
    | zero => simp only [pathAvg,List.prod_nil,inv_one,one_mul,Nat.zero_add] at *
              rw [(μ.walk n).off a ha,zero_mul]
    | succ j ih =>
      rw [pathAvg]
      refine (μ.avg_congr (g := fun _ => 0) ?_).trans (μ.avg_const _)
      intro x hx
      have h : x⁻¹*a ∉ (μ.walk (j+n)).supp := by
        intro hm
        apply ha
        rw [Nat.succ_add,walk]
        simpa only [mul_inv_cancel_left] using μ.pair_mem _ hx hm
      simp only [List.prod_cons,mul_inv_rev,mul_assoc]
      exact ih _ h (fun p => g (x::p))
  by_cases h : z ∈ (μ.walk (k+n)).supp
  · rw [←pull]
    simp only [posterior,←mul_assoc,mul_div_cancel₀ _ ((μ.walk _).pos _ h).ne']
  · rw [(μ.walk _).off z h,zero_mul,factors k z h f]

def prefixTV (k n : ℕ) :=
  (μ.walk (k+n)).avg (fun z => μ.pathAvg k (fun p => |μ.posterior k n z p - 1|)) / 2

lemma prefix_eq (k n : ℕ) :
    μ.prefixTV k n = (μ.walk k).tv (μ.walk n) := by
  unfold prefixTV tv posterior ratio
  rw [blocks]
  congr 1
  apply avg_congr
  intro z _
  exact μ.path_product k (fun x =>
    |(μ.walk n).w (x⁻¹*z)/((μ.walk k).prod (μ.walk n)).w z - 1|)

theorem prefix_bound (k n : ℕ) : μ.prefixTV k n ^ 2 ≤ 2*k*μ.rate (n+1) := by
  rw [prefix_eq]
  apply le_trans ((μ.walk k).tv_bound (μ.walk n))
  rw [←entropy_diff,←blocks,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  induction k with
  | zero => simp
  | succ k ih =>
    have h : μ.mutualInfo (k+n) ≤ μ.rate (n+1) :=
      (μ.mutual_anti (show (n+1)-1 ≤ k+n by omega)).trans (μ.mutual_rate (by omega))
    rw [mutual_eq] at h
    rw [Nat.succ_add,Nat.cast_succ]
    linarith

theorem prefix_limit (h : μ.Divergent) (k : ℕ) :
    Tendsto (μ.prefixTV k) atTop (𝓝 0) := by
  have ht := (μ.rate_zero h).comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun n : ℕ => √(2*(k:ℝ) * μ.rate (n+1))) atTop (𝓝 0) := by
    simpa using ((ht.const_mul (2*(k:ℝ))).sqrt)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    rw [prefix_eq]
    exact tv_nonneg _ _
  · intro n
    exact le_sqrt_of_sq_le (μ.prefix_bound _ _)

end RandomWalks.Law
