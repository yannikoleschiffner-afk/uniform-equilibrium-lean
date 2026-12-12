import UniformEquilibrium.BranchFloors
import UniformEquilibrium.AllocationCompletion

/-! A communicating family with one common strict component cannot
straddle the original pending set. The finite closed components separate
a neighborhood of their common critical label. -/
noncomputable section
namespace UE.Game.Completion
open Filter Topology Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {K H : Finset S} {η c a : ℝ} {D : G.Data}
    {w α : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W Y : S → Set (I → ℝ)} {n : S → ℝ}
variable (h : Completion D η V a U H W Y) (F : Phase D η c V a U n w H u W)
include h F

theorem pending_closure (hs : s ∈ H) : w ∈ closure (Y s) :=
  (F.pending s hs).approach ((h.tuple s).2 (F.unsolved s hs))
    (closure_minimal (h.subset s) (part_closed ((F.event.upper s).2 (F.unsolved s hs))
      (through_closed (F.land.potential.smooth s).continuous _ _ _)))

/-- A new floor cannot be reached for the first time on one side of a
pending merger, even when the member that attains the floor is a
different state. -/
theorem pending_floors (reg : Region D η c V K α) (hm : ∀ s ∈ K, Minima (Y s) α)
    (floors : ∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) →
      ∀ t ∈ K, α i = D.lo η t i) (hs : s ∈ K) (hp : s ∈ H) :
    Regular.Floors D η K α := by
  intro t ht i he
  have hc := (h.tuple t).2 (reg.unsolved t ht)
  obtain ⟨x,hx,hxi⟩ := (hm t ht).attain i
  have hbox : Y t ⊆ D.box η t := by
    rw [Data.box_eq]
    exact (part_subset hc).trans Set.inter_subset_left
  have agree := reg.agree_on_closure ht hs (hm t ht) hbox hx
  have hhi : D.lo η t i < G.high s i := D.nondegenerate F.land.small.1.le t i
  exact floors t ht i (F.land.generic.floor_shared_peak (F.land.potential.smooth t)
    (F.pending s hp).peak hc hx (hxi.trans he) hhi agree)

theorem pending_dichotomy (one : ∀ s ∉ H, U s = closure (W s))
    (reg : Region D η c V K α) (hm : ∀ s ∈ K, Minima (Y s) α)
    (same : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t)
    (floors : ∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) →
      ∀ t ∈ K, α i = D.lo η t i) :
    K ⊆ H ∨ Disjoint K H := by
  by_cases hd : Disjoint K H
  · exact .inr hd
  obtain ⟨s,hs,hp⟩ := Finset.not_disjoint_iff.mp hd
  have hf := h.pending_floors F reg hm floors hs hp
  have hw := h.pending_closure F hp
  have fork := F.pending s hp
  have part := (h.tuple s).2 (reg.unsolved s hs)
  left
  intro t ht
  by_contra hn
  have eq := same s hs t ht
  have he : U t = closure (Y s) := by rw [one t hn,← h.fixed t hn,eq]
  have hw' : w ∈ U t := he.symm ▸ hw
  have hu := (F.event.upper t).2 (reg.unsolved t ht)
  have hc := F.land.potential.smooth
  have hsep := part_complement_closed hu (through_closed (hc t).continuous _ _ _)
    (F.land.generic.finite_through hc t a)
  have near := reg.shared_near hs ht ((hm s hs).lower w hw) fork.peak.1.2
    (fun i hi => hf t ht i hi s hs)
  have loc : ∀ᶠ z in 𝓝 w, z ∈ below (V s) (D.lo η s) (G.high s) a → z ∈ Y s := by
    filter_upwards [near,hsep.isOpen_compl.mem_nhds (show w ∈ _ from fun h' => h'.2 hw')]
      with z hz hz' hbelow
    have low : V t z < a := hz.1.symm.trans_lt hbelow.2
    have mem : z ∈ U t := by_contra fun hno => hz' ⟨⟨hz.2 hbelow.1,low.le⟩,hno⟩
    exact part_mem_of_closure part hbelow (he ▸ mem)
  rcases fork.shape with hb | ⟨X,Z,hX,hZ,hne,_,hx,hz⟩
  · obtain ⟨z,hz⟩ := part_nonempty part
    have heq : z = w := Set.mem_singleton_iff.mp (hb ▸ h.subset s hz)
    exact (show V s z < a from (part_subset part hz).2).ne
      ((congrArg (V s) heq).trans fork.peak.2.1)
  obtain ⟨x,hx',hxX⟩ := mem_closure_iff_nhds.mp hx _ loc
  obtain ⟨z,hz',hzZ⟩ := mem_closure_iff_nhds.mp hz _ loc
  exact hne ((part_eq_of_meet hX part hxX (hx' (part_subset hX hxX))).trans
    (part_eq_of_meet part hZ (hz' (part_subset hZ hzZ)) hzZ))

#print axioms pending_floors
#print axioms pending_dichotomy
end UE.Game.Completion
