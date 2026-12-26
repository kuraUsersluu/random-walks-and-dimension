import RandomWalks.WeightedFilling

open Finset Filter Real
open scoped RealInnerProductSpace Topology BigOperators
noncomputable section

namespace RandomWalks.Weighted
variable {V : Type*} (G : Weighted V) (o : V) (h : G.Escapes) {v : ℝ}

def u (v : ℝ) (x : V) := ⨆ n, G.fill o v n x
def terminal (v : ℝ) (x : V) := G.source o x+G.P (G.u o v) x-G.u o v x
def cost (v : ℝ) := ∑' x, G.m x*G.u o v x

include h

/-- A divergent site would force all its neighbors to diverge. The
finite domain of the filling iterations cannot contain such a set. -/
theorem fill_bounded (hv : 0 < v) (x : V) :
    BddAbove (Set.range (fun n => G.fill o v n x)) := by
  classical
  obtain ⟨S,_,hS⟩ := G.fill_domain o hv
  let bad := fun z => ¬ BddAbove (Set.range (fun n => G.fill o v n z))
  have hb (z : V) (hz : bad z) : z ∈ S := by
    by_contra he
    apply hz
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact le_of_not_gt fun hk => he ((hS z).mpr ⟨k,hk⟩)
  by_contra hx
  have hn : (S.filter bad).Nonempty := ⟨x,mem_filter.mpr ⟨hb x hx,hx⟩⟩
  obtain ⟨z,hz,y,hy,he⟩ := h _ hn
  have hn' : ¬ bad y := fun t => he (mem_filter.mpr ⟨hb y t,t⟩)
  have hu : BddAbove (Set.range (fun n => G.fill o v n y)) := not_not.mp hn'
  obtain ⟨C,hC⟩ := hu
  apply (mem_filter.mp hz).2
  have hp := G.edge _ _ (G.undirected hy)
  refine ⟨(C+1/v)/G.p y z,?_⟩
  rintro _ ⟨n,rfl⟩
  have hi : G.fill o v (n+1) y ≤ C := hC ⟨n+1,rfl⟩
  rw [le_div_iff₀ hp]
  linarith only [G.P_at (G.fill_nonneg o v n) (G.undirected hy),
    G.fill_cap o v n y,hi,G.source_nonneg o y]

theorem limit (hv : 0 < v) (x : V) :
    Tendsto (fun n => G.fill o v n x) atTop (𝓝 (G.u o v x)) :=
  tendsto_atTop_ciSup (G.fill_mono o v x) (G.fill_bounded o h hv x)

lemma u_nonneg (hv : 0 < v) (x : V) : 0 ≤ G.u o v x :=
  ge_of_tendsto (G.limit o h hv x) (Eventually.of_forall (fun n => G.fill_nonneg o v n x))

theorem domain (hv : 0 < v) :
    ∃ S : Finset V, (∑ x ∈ S, G.m x) ≤ v ∧ ∀ x, x ∈ S ↔ 0 < G.u o v x := by
  obtain ⟨S,hm,hS⟩ := G.fill_domain o hv
  refine ⟨S,hm,?_⟩
  intro x
  rw [hS]
  constructor
  · rintro ⟨n,hn⟩
    exact hn.trans_le (le_ciSup (G.fill_bounded o h hv x) n)
  · exact fun hx => ((G.limit o h hv x).eventually_const_lt hx).exists

theorem fixed (hv : 0 < v) (x : V) :
    G.u o v x = max 0 (G.source o x + G.P (G.u o v) x - 1/v) := by
  have hs := ((G.limit o h hv x).comp (tendsto_add_atTop_nat 1))
  have ht := ((G.P_lim (G.limit o h hv) x).const_add (G.source o x)).sub_const (1/v)
  apply tendsto_nhds_unique hs
  simpa only [Function.comp_def,fill] using (tendsto_const_nhds (x := (0:ℝ))).max ht

theorem terminal_bounds (hv : 0 < v) (x : V) :
    G.terminal o v x ∈ Set.Icc 0 (1/v) := by
  have hu : 0 ≤ G.source o x + G.P (G.u o v) x :=
    add_nonneg (G.source_nonneg o x) (G.P_nonneg (G.u_nonneg o h hv) x)
  unfold terminal
  rw [G.fixed o h hv x]
  exact ⟨sub_nonneg.mpr (max_le hu (sub_le_self _ (by positivity))),
    sub_le_comm.mp (le_max_right _ _)⟩

theorem filled (hv : 0 < v) {x : V} (hx : 0 < G.u o v x) :
    G.terminal o v x = 1/v := by
  have he := G.fixed o h hv x
  rw [he,lt_max_iff] at hx
  rw [max_eq_right ((hx.resolve_left (lt_irrefl _)).le)] at he
  unfold terminal
  linarith only [he]

theorem maximum (hv : 0 < v) (x : V) : G.u o v x ≤ G.u o v o := by
  obtain ⟨S,_,hS⟩ := G.domain o h hv
  have hu (z : V) (hz : z ∉ S) : G.u o v z ≤ 0 := le_of_not_gt (mt (hS z).mpr hz)
  by_cases hx : x ∈ S
  · obtain ⟨y,hy,hm⟩ := exists_max_image S (G.u o v) ⟨x,hx⟩
    have hw : ∀ z, G.u o v z ≤ G.u o v y := fun z => by
      by_cases hz : z ∈ S
      · exact hm z hz
      · exact (hu z hz).trans (G.u_nonneg o h hv y)
    by_cases hz : y = o
    · exact (hw x).trans_eq (congrArg (G.u o v) hz)
    have he := G.filled o h hv ((hS y).mp hy)
    rw [terminal,source,if_neg hz] at he
    have hp := (G.P_mono hw y).trans_eq (G.P_constant _ _)
    linarith only [he,hp,show 0 < 1/v by positivity]
  exact (hu x hx).trans (G.u_nonneg o h hv o)

theorem cost_sum (hv : 0 < v) :
    HasSum (fun x => G.m x*G.u o v x) (G.cost o v) := by
  obtain ⟨S,_,hS⟩ := G.domain o h hv
  have hz (x : V) (hx : x ∉ S) : G.m x * G.u o v x = 0 := by
    rw [le_antisymm (le_of_not_gt (mt (hS x).mpr hx)) (G.u_nonneg o h hv _),mul_zero]
  exact (hasSum_sum_of_ne_finset_zero hz).summable.hasSum

end RandomWalks.Weighted
