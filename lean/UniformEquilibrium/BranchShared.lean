import UniformEquilibrium.BranchMinima

/-! Communication at the coordinate minima forces agreement near
the whole member component. When all active floors are shared, the
upper continuation is common up to the next activation. -/
noncomputable section
namespace UE.Game
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {x α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Set (I → ℝ)}

theorem Communicates.raise {m : S → I → ℝ} {r r' : ℝ}
    (h : G.Communicates m α r C) (hα : ∀ i, α i + r ≤ x i + r') :
    G.Communicates m x r' C := by
  intro s hs t ht
  have he : Relation.ReflTransGen (G.Edge m α r C) s t := h s hs t ht
  refine Relation.ReflTransGen.mono ?_ s t he
  rintro a v ⟨ha,y,hy,hv⟩
  exact ⟨ha,y,⟨hy.1,fun i d => (hy.2 i d).trans (hα i)⟩,hv⟩

namespace Region
variable (R : Region D η c V C α)
include R

theorem at_label (hl : α ≤ x) (hu : x ≤ G.high s) : Region D η c V C x := by
  refine ⟨R.land,R.unsolved,fun t ht => ?_,
    R.comm.raise (fun i => add_le_add_left (hl i) _)⟩
  rw [Data.box_eq]
  exact ⟨fun i => ((R.box t ht i).1).trans (hl i),hu⟩

theorem common_above (hs : s ∈ C) (ht : t ∈ C) (hl : α ≤ x) (hu : x ≤ G.high s) :
    V s =ᶠ[𝓝 x] V t := by
  have hx := R.at_label hl hu
  exact R.land.potential.common R.unsolved hx.box R.land.small.1
    R.land.small.2.le hx.comm hs ht

theorem agree_on_closure (hs : s ∈ C) (ht : t ∈ C) (hm : Minima L α)
    (hb : L ⊆ D.box η s) (hx : x ∈ closure L) : V s =ᶠ[𝓝 x] V t := by
  rw [Data.box_eq] at hb
  exact R.common_above hs ht (hm.lower x hx) (closure_minimal hb isClosed_Icc hx).2

theorem shared_near (hs : s ∈ C) (ht : t ∈ C) (hl : α ≤ x) (hu : x ≤ G.high s)
    (hf : ∀ i, α i = D.lo η t i → α i = D.lo η s i) :
    ∀ᶠ y in 𝓝 x, V s y = V t y ∧
      (y ∈ Icc (D.lo η s) (G.high s) → y ∈ Icc (D.lo η t) (G.high t)) := by
  have he (i : I) : ∀ᶠ y in 𝓝 x, D.lo η s i ≤ y i → D.lo η t i ≤ y i := by
    rcases (show D.lo η t i ≤ α i from (R.box t ht i).1).eq_or_lt with h | h
    · rw [← hf i h.symm,h]
      exact Eventually.of_forall (fun _ hz => hz)
    filter_upwards [((continuous_apply i).tendsto x).eventually
      (eventually_gt_nhds (h.trans_le (hl i)))] with y hy _
    exact hy.le
  filter_upwards [R.common_above hs ht hl hu,eventually_all.mpr he] with y hy hy'
  exact ⟨hy,fun hz => ⟨fun i => hy' i (hz.1 i),hz.2⟩⟩

theorem upper_inclusion (hs : s ∈ C) (ht : t ∈ C)
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α)
    (hf : ∀ i, α i = D.lo η t i → α i = D.lo η s i) :
    ∀ᶠ r in 𝓝 b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → X ⊆ below (V t) (D.lo η t) (G.high t) r := by
  let U := {y | V s y = V t y ∧
    (y ∈ Icc (D.lo η s) (G.high s) → y ∈ Icc (D.lo η t) (G.high t))}
  have hu : L ⊆ interior U := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      (R.shared_near hs ht (hm.lower z (subset_closure hz)) (part_subset hl hz).1.2 hf)
  have hc := R.land.potential.smooth
  have hfin := R.land.generic.finite_through hc s b
  filter_upwards [upper_part_subset (hc s).continuous hl hfin isOpen_interior hu]
    with r hr X hX hL z hz
  have hz' : z ∈ U := interior_subset (hr X hX hL (subset_closure hz))
  have ha := part_subset hX hz
  exact ⟨hz'.2 ha.1, hz'.1.symm.trans_lt ha.2⟩

theorem upper_common
    (hl : ∀ s ∈ C, L ∈ parts (through (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α)
    (hf : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i) :
    ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ t ∈ C,
      ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ∀ Y ∈ parts (below (V t) (D.lo η t) (G.high t) r),
      (L ∩ X).Nonempty → (L ∩ Y).Nonempty → X = Y := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
  have h₁ := R.upper_inclusion hs ht (hl s hs) hm (fun i h => hf t ht i h s hs)
  have h₂ := R.upper_inclusion ht hs (hl t ht) hm (fun i h => hf s hs i h t ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with r hr hr₁ hr₂ X hX Y hY hx hy
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hw'⟩ := hy
  have hzY := part_grow (through_below hr) (hl t ht) hY hw hw' hz
  refine Set.Subset.antisymm ?_ ?_
  · rw [part_eq hY hzY]
    exact (part_preconnected hX).subset_connectedComponentIn hz'
      (hr₁ X hX ⟨z,hz,hz'⟩)
  rw [part_eq hX hz']
  exact (part_preconnected hY).subset_connectedComponentIn hzY
    (hr₂ Y hY ⟨z,hz,hzY⟩)

#print axioms agree_on_closure
#print axioms upper_common
end Region

theorem Data.mem_interior_box :
    x ∈ interior (D.box η s) ↔ ∀ i, D.lo η s i < x i ∧ x i < G.high s i := by
  rw [Data.box_eq,← pi_univ_Icc,interior_pi_set (finite_univ : (Set.univ : Set I).Finite)]
  simp only [Set.mem_pi,interior_Icc,mem_univ,forall_const,mem_Ioo]

namespace Landscape
variable (P : Landscape D η c V)
include P

theorem interior_label {U : Set (I → ℝ)}
    (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hx : x ∈ closure L) (hu : U ∈ 𝓝 x) :
    ∃ z ∈ L, z ∈ U ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := part_interior (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hx hu
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

theorem approx_label (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α) {k : I} {r : ℝ} (hr : α k < r) :
    ∃ z ∈ L, z k < r ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := hm.approx (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hr
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

theorem decrease_label (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hx : x ∈ L) {k : I} (hk : D.lo η s k < x k) :
    ∃ z ∈ L, z k < x k ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := part_interior_decrease (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hx hk
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

/-- All previously active floors remain attained, and no new one
appears in an immediate continuation above the closed level. -/
theorem upper_floors
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α) :
    ∀ᶠ r in 𝓝[>] b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β →
        ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i := by
  have hb := hm.bounds ((part_subset hl).trans inter_subset_left)
  have hc := P.potential.smooth
  have hf := P.generic.finite_through hc s b
  let U := {z : I → ℝ | ∀ i, D.lo η s i < α i → D.lo η s i < z i}
  have hu : L ⊆ interior U := by
    intro z hz
    refine mem_interior_iff_mem_nhds.mpr ?_
    change ∀ᶠ y in 𝓝 z, ∀ i, D.lo η s i < α i → D.lo η s i < y i
    refine eventually_all.mpr fun i => eventually_all.mpr fun h => ?_
    exact ((continuous_apply i).tendsto z).eventually
      (eventually_gt_nhds (h.trans_le (hm.lower z (subset_closure hz) i)))
  have hp := upper_part_subset (hc s).continuous hl hf isOpen_interior hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp]
    with r hr h X hX hL β hβ i
  constructor
  · intro he
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := hβ.attain i
    have hu' : z ∈ U := interior_subset (h X hX hL hz)
    exact (hu' i (lt_of_le_of_ne (hb.1 i) (Ne.symm hn))).ne (hz'.trans he).symm
  intro hi
  obtain ⟨z,hz,hz'⟩ := hL
  have hsub := part_grow (through_below hr) hl hX hz hz'
  exact le_antisymm ((hβ.le hm hsub i).trans_eq hi)
    ((hβ.bounds ((part_subset hX).trans inter_subset_left)).1 i)

#print axioms upper_floors
end Landscape
end UE.Game
