import RandomWalks.FieldSymbols

open Finset Module Real
open scoped BigOperators Classical
noncomputable section

namespace RandomWalks.Fields

variable (R : Type*) [Field R] [Fintype R] {T E : Type*} [Fintype T]
    [AddCommGroup E] [Module R E] (v : T → E)

omit [Fintype R] in
lemma affine_fiber (b : E) (x : T → R) :
    Nat.card {y : T → R // b + encode R v y = b + encode R v x} =
      Nat.card (encode R v).ker := by
  simp only [add_right_inj]
  exact fiber _ x

theorem symbol_probability (b : E) (x : T → R) :
    ((uniform (T → R)).image (fun y => b + encode R v y)).w (b + encode R v x) =
      1 / (Nat.card R : ℝ) ^ rank R v := by
  rw [uniform_image,affine_fiber,card_dim R ((encode R v).ker),
    ←Nat.card_eq_fintype_card, Nat.card_fun,Nat.card_eq_fintype_card (α := T),←rank_add_nullity R v]
  push_cast
  have hp : 0 < (Nat.card R:ℝ) := by exact_mod_cast Nat.card_pos
  rw [pow_add]
  field_simp

theorem symbol_entropy (b : E) :
    ((uniform (T → R)).image (fun y => b + encode R v y)).entropy =
      rank R v * log (Nat.card R) := by
  rw [Law.entropy,Law.image_avg]
  simp only [Law.info,symbol_probability,log_div one_ne_zero
      (pow_ne_zero _ (by exact_mod_cast (Nat.card_pos (α := R)).ne' : (Nat.card R:ℝ) ≠ 0)),
    log_one,zero_sub,neg_neg,log_pow,Law.avg_const]

end RandomWalks.Fields
