import RandomWalks.ObstacleSpectral

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Dimension.Obstacle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : Obstacle E) {γ v w r : ℝ}

lemma S_mono : Monotone A.S := by
  apply monotone_nat_of_le_succ
  intro n
  rw [S,S,sum_range_succ]
  exact le_add_of_nonneg_right (A.ret _)

lemma late_block (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)*evenPart A.p n ≤ 3*(A.S (2*n)-A.S n) := by
  let m := (n+1)/2
  have hi (k : ℕ) (hk : m+k ≤ n) :
      A.S (2*m) + k*evenPart A.p n ≤ A.S (2*(m+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := ih (by omega)
      rw [S] at ht
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,←add_assoc,S,S,
        Nat.mul_succ,sum_range_succ,sum_range_succ]
      apply le_trans (add_le_add ht (A.even_antitone (show m+k ≤ n by omega)))
      exact le_add_of_nonneg_right (A.ret _)
  have hm : m ≤ n := by unfold m; omega
  have ht := hi (n-m) (by omega)
  rw [Nat.add_sub_of_le hm] at ht
  have he : (n:ℝ) ≤ 3*((n-m:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 3*(n-m) by unfold m; omega)
  have hp : 0 ≤ evenPart A.p n := A.ret _
  have hs := A.S_mono (show n ≤ 2*m by unfold m; omega)
  linarith only [ht,hs,mul_le_mul_of_nonneg_right he hp]

/-- All finite return sums can be estimated using a single cap and
a geometric bound for the subsequent increases in the potential. -/
lemma cap_tail (hr : r < 0) (hv : 0 < v)
    (ht : ∀ x, v ≤ x → A.T x/x ≤ x^r) (n : ℕ) :
    A.S n ≤ A.U v + (3/(1-(2:ℝ)^r)+1)*v^r := by
  have hp : 0 < 1-(2:ℝ)^r := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) hr)
  let C := 3/(1-(2:ℝ)^r)
  have hc : 0 < C := by unfold C; positivity
  have hq : C * (1-(2:ℝ)^r) = 3 := div_mul_cancel₀ _ hp.ne'
  have hg (k : ℕ) : v ≤ (2:ℝ)^k*v := le_mul_of_one_le_left hv.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hi (k : ℕ) : A.U ((2:ℝ)^k*v) + C*((2:ℝ)^k*v)^r ≤ A.U v+C*v^r := by
    induction k with
    | zero => simp
    | succ k ih =>
      let x := (2:ℝ)^k*v
      have hx : 0 < x := hv.trans_le (hg k)
      have he : (2:ℝ)^(k+1)*v = 2*x := by rw [pow_succ']; unfold x; ring
      rw [he]
      have hs := A.U_step (show 0 < 2*x by positivity)
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
      have hu := ht (2*x) (by rw [←he]; exact hg _)
      have hw : (2*x)^r ≤ x^r := rpow_le_rpow_of_nonpos hx (by linarith) hr.le
      rw [mul_rpow (by norm_num) hx.le]
      have hz := congrArg (fun y : ℝ => y*x^r) hq
      change A.U x+C*x^r ≤ A.U v+C*v^r at ih
      dsimp only at hz
      linarith only [ih,hz,hs,hu,hw]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((n:ℝ)/(v^r*v)) (by norm_num : (1:ℝ)<2)
  have hw : 0 < (2:ℝ)^k*v := by positivity
  have hz : (n:ℝ)/((2:ℝ)^k*v) ≤ v^r := by
    rw [div_le_iff₀ hw]
    linarith only [(div_lt_iff₀ (by positivity : 0 < v^r*v)).mp hk]
  change A.S n ≤ A.U v + (C+1)*v^r
  linarith only [A.S_upper hw n,hi k,hz,show 0 < C*((2:ℝ)^k*v)^r by positivity]

theorem summable (hg : A.Growth γ) (hγ : γ < 1) : Summable A.p := by
  let r := (γ-1)/2
  obtain ⟨v,hv⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (A.growth_bound hg (show γ < 1+r by unfold r; linarith)))
  have hs := A.cap_tail (show r < 0 by unfold r; linarith)
    (hv v le_rfl).1 (fun x hx => (hv x hx).2)
  exact ReturnTail.summable A.ret
    ((show 0 ≤ A.S 0 by simp [S]).trans (hs 0)) (fun n => hs (n+1))

lemma bounded (hg : A.Growth γ) (hγ : γ < 1) :
    ∀ v, 0 < v → A.U v ≤ ∑' n, A.p n := by
  intro v hv
  have hs := A.summable hg hγ
  have hzero : Tendsto (fun n : ℕ => ‖(A.P^n) A.f‖) atTop (𝓝 0) := by
    have ht : Summable (evenPart A.p) := hs.comp_injective
      (show Function.Injective (fun i : ℕ => 2*i) from fun i j e => by dsimp at e; omega)
    have hu := ht.tendsto_atTop_zero.sqrt
    simpa [A.even_norm] using hu
  have hlim := (hs.hasSum.tendsto_sum_nat.add (hzero.mul_const ‖A.u v‖))
  simpa using ge_of_tendsto (b := A.U v) hlim (Eventually.of_forall (fun n => by
    change A.U v ≤ A.S n + ‖(A.P^n) A.f‖ * ‖A.u v‖
    linarith only [A.deficit hv n]))

end RandomWalks.Dimension.Obstacle
