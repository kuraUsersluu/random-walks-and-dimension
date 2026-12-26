import RandomWalks.DoublePath

open Finset Filter Real
open scoped Topology BigOperators
noncomputable section

namespace RandomWalks
namespace Hitting
namespace Rings

/-- The array is indexed from zero so the first cell has exponent j+1. -/
def K (d : ℝ) (j : ℕ) : ℝ := ((2:ℝ)^(d-2))^(j+1)
def scale (b : ℝ) (j : ℕ) : ℝ := ((j+1:ℕ):ℝ)^b

def low (k t : ℝ) : ℝ := k*t/(2*(k+t))
def high (k t : ℝ) : ℝ := k*(2*k+t)/(2*(k+t))
def extra (k t : ℝ) : ℝ := (3*k+2*t)/(k*(2*k+t))

def resistance (d b : ℝ) (j : ℕ) : ℝ :=
  (scale b j)⁻¹ + extra (K d j) (scale b j)

def left : ℕ → ℕ
  | 0 => 2
  | j+1 => 2^j

def right (j : ℕ) : ℕ := 2^j

lemma left_pos (j : ℕ) : 0 < left j := by cases j <;> simp [left]
lemma right_pos (j : ℕ) : 0 < right j := by unfold right; positivity
lemma K_pos (d : ℝ) (j : ℕ) : 0 < K d j := by unfold K; positivity
lemma scale_pos (b : ℝ) (j : ℕ) : 0 < scale b j := by unfold scale; positivity
lemma low_pos {k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < low k t := by unfold low; positivity
lemma high_pos {k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < high k t := by unfold high; positivity
lemma extra_pos {k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < extra k t := by unfold extra; positivity

lemma extra_le {k t : ℝ} (hk : 0 < k) (ht : 0 < t) : extra k t ≤ 2/k := by
  rw [extra,div_le_div_iff₀ (by positivity) hk]
  linarith only [sq_nonneg k]

lemma total_conductance {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    low k t + high k t = k := by
  unfold low high
  field_simp
  ring

lemma path_resistance {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    (low k t)⁻¹ + (high k t)⁻¹ = 2*(t⁻¹ + extra k t) := by
  unfold low high extra
  field_simp
  ring

lemma loss {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    t⁻¹ + extra k t - 2/k = (2*k)/(t*(2*k+t)) := by
  unfold extra
  field_simp
  ring

def conductance (d b : ℝ) (j : ℕ) (z : Bool) :=
  if z then high (K d j) (scale b j) else low (K d j) (scale b j)

lemma conductance_pos (d b : ℝ) (j : ℕ) (z : Bool) : 0 < conductance d b j z := by
  unfold conductance
  split
  · exact high_pos (K_pos _ _) (scale_pos _ _)
  · exact low_pos (K_pos _ _) (scale_pos _ _)

def edge (d b : ℝ) (j : ℕ) (z : Bool) (i : ℕ) :=
  if i < left j then ((left j:ℝ)*conductance d b j z)⁻¹
  else ((right j:ℝ)*conductance d b j (!z))⁻¹

lemma edge_pos (d b : ℝ) (j : ℕ) (z : Bool) (i : ℕ) : 0 < edge d b j z i := by
  rw [edge]
  split
  · exact inv_pos.mpr (mul_pos (by exact_mod_cast left_pos j) (conductance_pos _ _ _ _))
  · exact inv_pos.mpr (mul_pos (by exact_mod_cast right_pos j) (conductance_pos _ _ _ _))

lemma path_sum (d b : ℝ) (j : ℕ) (z : Bool) :
    ∑ i ∈ range (left j+right j), edge d b j z i = 2*resistance d b j := by
  have hp : 0 < (left j:ℝ) := by exact_mod_cast left_pos j
  have hq : 0 < (right j:ℝ) := by exact_mod_cast right_pos j
  have u : (∑ i ∈ range (left j), edge d b j z i) = (conductance d b j z)⁻¹ := by
    rw [sum_congr (s₂ := range (left j)) rfl
      (fun i hi => show edge d b j z i = ((left j:ℝ)*conductance d b j z)⁻¹
        from if_pos (mem_range.mp hi)),sum_const,card_range,nsmul_eq_mul]
    field_simp
  have v : (∑ i ∈ range (right j), edge d b j z (left j+i)) =
      (conductance d b j (!z))⁻¹ := by
    rw [sum_congr (s₂ := range (right j)) rfl
      (fun i _ => show edge d b j z (left j+i) = ((right j:ℝ)*conductance d b j (!z))⁻¹
        from if_neg (by omega)),sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [sum_range_add,u,v]
  cases z with
  | false => exact path_resistance (K_pos _ _) (scale_pos _ _)
  | true => rw [add_comm]; exact path_resistance (K_pos _ _) (scale_pos _ _)

def graph (d b : ℝ) : Arms where
  L j := left j+right j-1
  long j := by have := left_pos j; have := right_pos j; omega
  r := edge d b
  rp := edge_pos d b
  l := resistance d b
  lp j := add_pos (inv_pos.mpr (scale_pos _ _)) (extra_pos (K_pos _ _) (scale_pos _ _))
  total j z := by
    have h := left_pos j
    rw [Nat.sub_add_cancel (by omega : 1 ≤ left j+right j)]
    exact path_sum d b j z

lemma root_mass (d b : ℝ) : (graph d b).outWeight 0 = 2*K d 0 := by
  simp only [Arms.outWeight,graph,edge,left,show (0:ℕ) < 2 by norm_num,if_true,
    inv_inv,Nat.cast_ofNat,←mul_add]
  exact congrArg (fun x => 2*x) (total_conductance (K_pos _ _) (scale_pos _ _))

lemma summable_wired {d : ℝ} (hd : 2 < d) :
    Summable (fun j => 2/K d j) := by
  have hp : 1 < (2:ℝ)^(d-2) :=
    one_lt_rpow (by norm_num) (sub_pos.mpr hd)
  have hu : 0 < (2:ℝ)^(d-2) := by positivity
  have hs := summable_geometric_of_lt_one (inv_pos.mpr hu).le ((inv_lt_one₀ hu).mpr hp)
  simpa only [K,div_eq_mul_inv,inv_pow] using ((summable_nat_add_iff 1).mpr hs).mul_left 2

lemma series {d : ℝ} (hd : 2 < d) (b : ℝ) :
    Summable (resistance d b) ↔ 1 < b := by
  have e (j : ℕ) : (scale b j)⁻¹ = Dimension.decay b (j+1) := by
    rw [scale,Dimension.decay,rpow_neg (by positivity)]
  rw [←Dimension.summable_decay,←summable_nat_add_iff (f := Dimension.decay b) 1]
  have ht (j : ℕ) := extra_pos (K_pos d j) (scale_pos b j)
  constructor
  · intro hs
    apply Summable.of_nonneg_of_le (fun j => Dimension.decay_nonneg b (j+1)) _ hs
    intro j
    rw [←e,resistance]
    exact le_add_of_nonneg_right (ht j).le
  · intro hs
    have hu := Summable.of_nonneg_of_le (fun j => (ht j).le)
      (fun j => extra_le (K_pos d j) (scale_pos b j)) (summable_wired hd)
    change Summable (fun j => resistance d b j)
    simpa only [resistance,e] using hs.add hu

def q (d b : ℝ) := returnProb (graph d b).walk (Arms.Vertex.hub 0)

theorem recurrent {d : ℝ} (hd : 2 < d) (b : ℝ) : q d b = 1 ↔ b ≤ 1 := by
  rw [q,Arms.return_iff]
  change ¬ Summable (resistance d b) ↔ _
  rw [series hd,not_lt]

theorem transient_value {d b : ℝ} (hd : 2 < d) (hb : 1 < b) :
    q d b = 1 - 1/(2*K d 0 * ∑' j, resistance d b j) := by
  have hs : Summable (graph d b).l := (series hd b).mpr hb
  have h := (graph d b).return_value hs
  rw [root_mass] at h
  exact h

theorem finite_time_limit (d b : ℝ) :
    Tendsto (byTime (graph d b).walk (Arms.Vertex.hub 0)) atTop (𝓝 (q d b)) :=
  return_limit _ _

end Rings
end Hitting
end RandomWalks
