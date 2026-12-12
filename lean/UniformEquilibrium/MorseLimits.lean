import UniformEquilibrium.MorseContinuation
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace UE.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d : I → ℝ} {a b : ℝ} {C D T L : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}

omit [DecidableEq I] in
/-- Closed limits from above are genuine Hausdorff limits, independent
of the point used to select the upper components. -/
theorem upper_limit (hv : Continuous V) (hl : L ∈ parts (through V lo hi a))
    (hf : (parts (through V lo hi a)).Finite) (hx : x ∈ L) :
    Tendsto (fun b => Metric.hausdorffDist
      (closure (connectedComponentIn (below V lo hi b) x)) L) (𝓝[>] a) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let T := ⋃ z ∈ L, Metric.ball z (ε/2)
  have ho : IsOpen T := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))
  have hs : L ⊆ T := fun z hz => mem_iUnion₂.mpr ⟨z,hz,Metric.mem_ball_self (half_pos he)⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (upper_part_subset hv hl hf ho hs)] with b hb h
  have hb' : a < b := hb
  have hxb := through_below hb' (part_subset hl hx)
  let D := connectedComponentIn (below V lo hi b) x
  have hd : D ∈ parts (below V lo hi b) := ⟨_,hxb,rfl⟩
  have hs' : L ⊆ closure D :=
    (part_grow (through_below hb') hl hd hx (mem_connectedComponentIn hxb)).trans subset_closure
  have hh : closure D ⊆ T := h D hd ⟨x,hx,mem_connectedComponentIn hxb⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_)
    (half_lt_self he)
  · intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hh hy)
    exact ⟨z,hz,(Metric.mem_ball.mp hzy).le⟩
  · intro z hz
    exact ⟨z, hs' hz, by rw [dist_self]; exact (half_pos he).le⟩

/-- A constrained stationary point on a nondegenerate box has strictly
positive derivative in each inward coordinate direction. -/
theorem Generic.normal_signs (hg : Generic W l u)
    (hbox : ∀ i, l s i < u s i) (hx : x ∈ Icc (l s) (u s))
    (hp : Stationary (W s) (l s) (u s) x) (j : I) :
    (x j = l s j → 0 < fderiv ℝ (W s) x (Pi.single j 1)) ∧
    (x j = u s j → fderiv ℝ (W s) x (Pi.single j 1) < 0) := by
  have hne := hg.normal_ne (hp.critical hx) (j := j)
  constructor
  · intro hl
    have hf : Feasible (l s) (u s) x (Pi.single j 1) := by
      intro i
      by_cases hi : i = j
      · subst i
        simp [hl, (hbox j).ne]
      · simp [Pi.single_eq_of_ne hi]
    exact lt_of_le_of_ne (hp _ hf) (hne (fun h => (mem_free.mp h).1.ne hl.symm)).symm
  · intro hu
    have hf : Feasible (l s) (u s) x (-Pi.single j 1) := by
      intro i
      by_cases hi : i = j
      · subst i
        simp [hu, (hbox j).ne']
      · simp [Pi.single_eq_of_ne hi]
    have hn := hp _ hf
    rw [map_neg,neg_nonneg] at hn
    exact lt_of_le_of_ne hn (hne (fun h => (mem_free.mp h).2.ne hu))

omit [DecidableEq I] in
/-- Any local minimum relative to the box is stationary. -/
theorem stationary_of_local_min (hv : ContDiff ℝ ∞ V) (hx : x ∈ Icc lo hi)
    (hm : IsLocalMinOn V (Icc lo hi) x) : Stationary V lo hi x := by
  by_contra hn
  obtain ⟨C,hc,hx',_⟩ := nonstationary_single hv hx hn
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
  obtain ⟨z,hz,hzc⟩ := mem_closure_iff_nhds.mp hx' _ hu
  exact (show V z < V x from (part_subset hc hzc).2).not_ge (hU ⟨hz,(part_subset hc hzc).1⟩)

#print axioms upper_limit
#print axioms Generic.normal_signs
end UE.Morse
