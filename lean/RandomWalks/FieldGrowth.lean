import RandomWalks.FieldMixture

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable (R : Type*) [Field R] [Fintype R] {T E A : Type*} [Fintype T]
  [AddCommGroup E] [Module R E]

/-- The full endpoint may contain other coordinates besides its
random translation. A deterministic projection recovers the translation. -/
lemma endpoint_entropy (v : T → E) (b : E) (endpoint : (T → R) → A) (read : A → E)
    (h : ∀ x, read (endpoint x) = b + encode R v x) :
    rank R v * log (Nat.card R) ≤ ((uniform (T → R)).image endpoint).entropy := by
  let P := uniform (T → R)
  have he : (P.image endpoint).image read = P.image (fun x => b + encode R v x) := by
    apply Law.mass_ext
    intro f
    simp only [Law.image_avg,h]
  have hh := (P.image endpoint).entropy_image read
  rw [he] at hh
  exact (symbol_entropy R v b).ge.trans hh

variable {Ω ι : Type*} [Fintype ι]
  {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ht : HasSum w 1)
  (v : Ω → T → E) (c : Ω → ℕ → T → ι)
  (endpoint : Ω → (T → R) → A) (read : A → E) (b : Ω → E)

include hw ht

theorem entropy_growth {e : ℕ → ℝ} {C : ℝ} (he : HasSum e C)
    (hn : ∀ ω, Nested (c ω)) (h₀ : ∀ ω, Function.Injective (c ω 0))
    (h₁ : ∀ ω, ∃ J, ∀ s t, c ω J s = c ω J t) (hv : ∀ ω t, v ω t ≠ 0)
    (hp : ∀ t j, (∑' ω, if ¬Direct R (v ω) (c ω j)
      {s | c ω (j+1) s = c ω (j+1) t} then w ω else 0) ≤ e j)
    (h : ∀ ω x, read (endpoint ω x) = b ω + encode R (v ω) x)
    {H : ℝ} (hH : let p := mix w (fun ω => (uniform (T → R)).image (endpoint ω));
             HasSum (fun a => p a * (-log (p a))) H) :
    Fintype.card T * (1-C) * log (Nat.card R) ≤ H := by
  let K := fun ω => (uniform (T → R)).image (endpoint ω)
  have hmix := mixture K hw ht hH
  have hu := expected_rank hw ht R v c he hn h₀ h₁ hv hp
  have hpos : 0 ≤ log (Nat.card R) := log_nonneg (by exact_mod_cast
    (show 1 ≤ Nat.card R from Nat.card_pos))
  apply le_trans (mul_le_mul_of_nonneg_right hu hpos)
  rw [←tsum_mul_right]
  refine le_trans (((rank_summable hw ht R v).mul_right _).tsum_le_tsum ?_ hmix.1) hmix.2
  intro ω
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (endpoint_entropy R (v ω) (b ω) (endpoint ω) read (h ω)) (hw ω)

end RandomWalks.Fields
