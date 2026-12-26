import RandomWalks.WalkDistance

open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section

namespace RandomWalks

/-! Coding an element of a finite word ball by a shortest word. -/
namespace WordLength
variable {G : Type*} [Group G] (d : WordLength G)

def alphabet := insert (1:G) d.finite.toFinset

lemma letter_mem {u : G} (hu : d.len u = 1) : u ∈ d.alphabet :=
  mem_insert_of_mem (d.finite.mem_toFinset.mpr hu)

lemma alphabet_pos : 0 < d.alphabet.card :=
  card_pos.mpr ⟨1,mem_insert_self _ _⟩

def ball : ℕ → Finset G
  | 0 => {1}
  | n+1 => (d.alphabet ×ˢ ball n).image (fun x => x.1*x.2)

lemma ball_card (n : ℕ) : (d.ball n).card ≤ d.alphabet.card ^ n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

lemma ball_mem {x : G} {n : ℕ} (h : d.len x ≤ n) : x ∈ d.ball n := by
  induction n generalizing x with
  | zero => simp only [ball,mem_singleton,(d.zero _).mp (by omega : d.len x = 0)]
  | succ n ih =>
    rw [ball]
    by_cases hx : x = 1
    · subst x
      exact mem_image.mpr ⟨(1,1),mem_product.mpr
        ⟨mem_insert_self _ _,ih (by rw [d.at_one]; omega)⟩,one_mul _⟩
    · obtain ⟨u,v,hu,hv,rfl⟩ := d.step x hx
      exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨d.letter_mem hu,ih (show d.len v ≤ n by omega)⟩,rfl⟩

lemma kraft (S : Finset G) :
    ∑ x ∈ S, (2*(d.alphabet.card:ℝ))⁻¹ ^ d.len x ≤ 2 := by
  let B : ℝ := d.alphabet.card
  have hb : 0 < B := by unfold B; exact_mod_cast d.alphabet_pos
  obtain ⟨M,hM⟩ := (S.finite_toSet.image d.len).bddAbove
  have maps : ∀ x ∈ S, d.len x ∈ range (M+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hM (Set.mem_image_of_mem _ hx)))
  rw [←sum_fiberwise_of_maps_to maps]
  apply le_trans (b := ∑ n ∈ range (M+1), ((1:ℝ)/2)^n)
  · refine sum_le_sum fun n _ => ?_
    let T := S.filter (fun x => d.len x = n)
    have hs : (T.card:ℝ) ≤ B^n := by
      have sub : T ⊆ d.ball n := fun x hx => d.ball_mem (mem_filter.mp hx).2.le
      unfold B
      exact_mod_cast (card_le_card sub).trans (d.ball_card n)
    change ∑ x ∈ T, (2*B)⁻¹ ^ d.len x ≤ _
    calc
      _ = ∑ _x ∈ T, (2*B)⁻¹ ^ n :=
        sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
      _ ≤ B^n * ((2*B)⁻¹)^n := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [←mul_pow]; congr 1; field_simp
  · have h := geom_sum_mul ((1:ℝ)/2) (M+1)
    linarith [show 0 ≤ ((1:ℝ)/2)^(M+1) by positivity]

lemma entropy_length (M : Law G) :
    M.entropy ≤ log 2 + log (2*(d.alphabet.card:ℝ)) * M.avg (fun g => (d.len g:ℝ)) := by
  let B := 2*(d.alphabet.card : ℝ)
  have h : 0 < (d.alphabet.card:ℝ) := by exact_mod_cast d.alphabet_pos
  have hb : 0 < B := by unfold B; positivity
  have hq : ∑ x ∈ M.supp, (B⁻¹ ^ d.len x) / 2 ≤ 1 := by
    simp only [div_eq_mul_inv,←sum_mul]
    unfold B
    linarith [d.kraft M.supp]
  have ht := M.cross_entropy (q := fun x => (B⁻¹ ^ d.len x)/2) (fun _ _ => by positivity) hq
  refine ht.trans_eq ?_
  change _ = log 2 + log B * M.avg _
  rw [←M.avg_smul,←M.avg_const (log 2),←M.avg_add]
  refine M.avg_congr fun x _ => ?_
  rw [log_div (by positivity) (by norm_num),log_pow,log_inv]
  ring

end WordLength

namespace Law
variable {G : Type*} [Group G] (μ : Law G)

/-- The even return cost is bounded by the Shannon entropy of the half-walk. -/
theorem cost_entropy (h : μ.Symmetric) (n : ℕ) :
    μ.evenCost n ≤ (μ.walk n).entropy := by
  let M := μ.walk n
  have hc := M.collision_pos
  have hh : M.avg (fun x => M.info x * (-1) - log M.collision) ≤
      M.avg (fun x => M.w x / M.collision - 1) := by
    refine M.avg_mono fun x hx => ?_
    have hu := log_le_sub_one_of_pos (div_pos (M.pos _ hx) hc)
    rw [log_div (M.pos _ hx).ne' hc.ne'] at hu
    unfold info
    linarith
  rw [avg_sub,avg_sub,avg_const,avg_const,avg_mul,avg_div,
    show M.avg M.w = M.collision from rfl,div_self hc.ne'] at hh
  rw [evenCost,info,h.return_eq]
  change -log M.collision ≤ M.avg M.info
  linarith

end Law

end RandomWalks
