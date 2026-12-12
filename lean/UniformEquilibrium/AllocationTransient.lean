import UniformEquilibrium.AllocationLevels
import UniformEquilibrium.Pending

/-! Side allocations below an event and the transient freezing step. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}

omit [DecidableEq I] in
theorem part_interior_approx {f : (I → ℝ) → ℝ} {l r w : I → ℝ}
    (hf : Continuous f) (hl : ∀ i, l i < r i) (hp : C ∈ parts (below f l r a))
    (hw : w ∈ closure C) :
    w ∈ closure (C ∩ {y | ∀ i, l i < y i ∧ y i < r i}) := by
  let R := Set.univ.pi (fun i => Set.Ioo (l i) (r i))
  have sub : R ⊆ Set.Icc l r := fun y hy =>
    ⟨fun i => (hy i (Set.mem_univ _)).1.le,fun i => (hy i (Set.mem_univ _)).2.le⟩
  have hb : Set.Icc l r ⊆ closure R := by
    unfold R
    rw [closure_pi_set]
    intro x hx i _
    dsimp only
    rw [closure_Ioo (hl i).ne]
    exact ⟨hx.1 i,hx.2 i⟩
  refine closure_minimal ?_ isClosed_closure hw
  intro x hx
  obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hx)
  rw [mem_closure_iff_nhds]
  intro Z hZ
  obtain ⟨y,⟨hy,hyo⟩,hyr⟩ := mem_closure_iff_nhds.mp
    (hb (part_subset hp hx).1) (Z ∩ O) (inter_mem hZ hO)
  exact ⟨y,hy,ho ⟨hyo,sub hyr⟩,fun i => hyr i (Set.mem_univ _)⟩

omit [∀ s i, Nonempty (A s i)] in
theorem selected_union (G : Game A) (s : S) (u : S → I → ℝ) (C L : Set (I → ℝ)) :
    G.selected s u (C ∪ L) = G.selected s u C ∪ G.selected s u L := by
  ext x
  exact and_or_left

omit [∀ s i, Nonempty (A s i)] in
theorem selected_disjoint (G : Game A) (s : S) (u : S → I → ℝ)
    (hc : C ∈ parts T) (hl : L ∈ parts T) (hne : C ≠ L) :
    Disjoint (G.selected s u C) (G.selected s u L) :=
  Set.disjoint_left.mpr fun _ hx hy => hne (part_eq_of_meet hc hl hx.2 hy.2)

theorem mapsTo.split {f : (I → ℝ) → ℝ} {l r : I → ℝ}
    (h : G.mapsTo s u (below f l r a)) (hf : Continuous f)
    (hc : C ∈ parts (below f l r a)) (hl : L ∈ parts (below f l r a)) (hne : C ≠ L) :
    G.allocation s u (closure C ∪ closure L) = G.allocation s u C + G.allocation s u L := by
  rw [allocation, selected_union, h.selected_closure hc, h.selected_closure hl]
  exact ind_union (G.ordinary_continuous s u) (isolated_selected hf hc h)
    (isolated_selected hf hl h) (G.selected_disjoint s u hc hl hne)

theorem Data.Tuple.single (hw : D.Tuple η V a W) (H : G.Landscape D η c V)
    (ha : 0 < a) (hs : ¬ G.Statewise s) (hwu : W ≤ U) (he : U s = closure (W s))
    {n : ℝ} (h : ∀ u, (∀ t, u t ∈ U t) → n = G.allocation s u (U s)) : hw.N s = n := by
  have hm := hw.outputs H ha hw.pick_mem s
  rw [h _ (fun t => hwu t (hw.pick_mem t)),he,allocation,hm.selected_closure ((hw s).2 hs)]
  rfl

theorem Data.Upper.transient (h : D.Upper η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s)
    (hpos : 0 < G.allocation s u (U s))
    (hlt : ∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) < a) :
    ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → 0 < G.allocation s v C) := by
  have hm : G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) :=
    fun x hx => ⟨(h.outputs H ha hu s x hx).1,hlt x hx⟩
  suffices ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      0 < G.allocation s u C by
    obtain ⟨C,hc,hcu,hp⟩ := this
    refine ⟨C,hc,hcu,?_⟩
    filter_upwards [allocation_stable H (h.inputs hu) hc hlt] with v hv hw
    exact hp.trans_eq (hv hw).symm
  cases H.generic.classify H.potential.smooth ((h s).2 hs) with
  | birth x hp he =>
    have hem : G.selected s u (U s) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      have heq : G.output u y = x := Set.mem_singleton_iff.mp (he ▸ hy.2)
      exact (hlt y hy.1).ne (heq ▸ hp.2.1)
    rw [allocation,hem,ind_empty (G.ordinary_continuous s u)] at hpos
    exact (lt_irrefl _ hpos).elim
  | single C hc he =>
    rw [he,allocation,hm.selected_closure hc] at hpos
    exact ⟨C,hc,he.ge,hpos⟩
  | merger x d C L _ _ _ hc hl ne he =>
    rw [he,hm.split (H.potential.smooth s).continuous hc hl ne] at hpos
    rcases lt_or_ge 0 (G.allocation s u C) with hp | hn
    · exact ⟨C,hc,he.symm ▸ Set.subset_union_left,hp⟩
    exact ⟨L,hl,he.symm ▸ Set.subset_union_right,by linarith⟩

theorem Pending.transient {F : Finset S} {w : I → ℝ} (P : Pending D η c V F a w u)
    (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) (hs : s ∈ F)
    (hpos : 0 < G.allocation s u (U s))
    (hno : ∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays F x) :
    ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → 0 < G.allocation s v C) := by
  refine h.transient P.land P.height hu (P.unsolved s hs) hpos fun x hx => ?_
  exact lt_of_le_of_ne (h.outputs P.land P.height hu s x hx).2
    (fun he => hno x hx ((P.top_iff hs hx).mp he))

#print axioms Pending.transient
#print axioms part_interior_approx
end UE.Game
