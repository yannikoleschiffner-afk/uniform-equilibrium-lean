import UniformEquilibrium.Allocation
import UniformEquilibrium.MorseContinuation

/-! Transport of the ordinary-game indices through regular and critical levels. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}

omit [∀ s i, Nonempty (A s i)] in
theorem selected_congr (h : ∀ x ∈ eqSet (G.ordinary s u), G.output u x ∈ C ↔ G.output u x ∈ L) :
    G.selected s u C = G.selected s u L := by
  ext x
  exact and_congr_right (h x)

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_closure (h : G.mapsTo s u T) (hc : C ∈ parts T) :
    G.selected s u (closure C) = G.selected s u C :=
  selected_congr fun x hx => ⟨part_mem_of_closure hc (h x hx), fun h' => subset_closure h'⟩

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_predecessor {R : Set (I → ℝ)}
    (h : G.mapsTo s u T) (ht : T ⊆ R) (hl : L ∈ parts R)
    (hc : C ∈ parts T) (hcl : C ⊆ L) (hu : ∃! C, C ∈ parts T ∧ C ⊆ L) :
    G.selected s u L = G.selected s u C := by
  apply selected_congr
  intro x hx
  refine ⟨fun hxl => ?_, fun hxc => hcl hxc⟩
  have hz : connectedComponentIn T (G.output u x) ∈ parts T := ⟨_, h x hx, rfl⟩
  have hm := mem_connectedComponentIn (h x hx)
  rwa [hu.unique ⟨hc,hcl⟩ ⟨hz, part_grow ht hz hl hm hxl⟩]

namespace Data

/-- Closed sublevel labels attached to the event itself. -/
def Upper (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) : Prop :=
  ∀ t, (G.Statewise t → U t = {D.v t}) ∧
    (¬ G.Statewise t → U t ∈ parts (through (V t) (D.lo η t) (G.high t) a))

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.inputs (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) : D.Inputs η u := by
  intro t
  constructor
  · intro ht
    simpa only [(h t).1 ht, Set.mem_singleton_iff] using hu t
  intro ht
  rw [D.box_eq]
  exact (part_subset ((h t).2 ht) (hu t)).1

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.le (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) (s : S)
    (hs : ¬ G.Statewise s) : V s (u s) ≤ a := (part_subset ((h s).2 hs) (hu s)).2

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.outputs (h : D.Upper η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (s : S) :
    G.mapsTo s u (through (V s) (D.lo η s) (G.high s) a) := by
  intro x hx
  have hw := h.inputs hu
  exact ⟨D.box_eq η s ▸ hw.output H.small.1.le hx,
    (H.potential.closed H.small.1.le H.small.2.le hw hx ha (h.le hu)).1⟩

theorem Tuple.upper (h : D.Tuple η V b U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hab : a < b) (hgap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    ∃ L, D.Upper η V a L ∧ L ≤ U ∧ ∀ u, (∀ t, u t ∈ L t) →
      ∀ s, ¬ G.Statewise s → h.N s = G.allocation s u (L s) := by
  have ex (s : S) : ∃ C : Set (I → ℝ), C ⊆ U s ∧ (G.Statewise s → C = {D.v s}) ∧
      (¬ G.Statewise s → C ∈ parts (through (V s) (D.lo η s) (G.high s) a)) := by
    by_cases hs : G.Statewise s
    · exact ⟨U s, subset_rfl, (h s).1, fun hn => (hn hs).elim⟩
    obtain ⟨C,⟨hc,hcu⟩,_⟩ :=
      H.generic.through_continuation H.potential.smooth hab hgap ((h s).2 hs)
    exact ⟨C,hcu,fun hn => (hs hn).elim,fun _ => hc⟩
  choose L sub sol act using ex
  have hl : D.Upper η V a L := fun s => ⟨sol s,act s⟩
  refine ⟨L,hl,sub,fun u hu s hs => ?_⟩
  have ht := hl.outputs H ha hu s
  have eq := ht.selected_predecessor
    (show through (V s) (D.lo η s) (G.high s) a ⊆ below (V s) (D.lo η s) (G.high s) b from
      fun _ hz => ⟨hz.1, lt_of_le_of_lt hz.2 hab⟩)
    ((h s).2 hs) ((hl s).2 hs) (sub s)
    (H.generic.through_continuation H.potential.smooth hab hgap ((h s).2 hs))
  rw [h.N_eq H (ha.trans hab) (u := u) (fun t => sub t (hu t)) hs, allocation, eq]
  rfl

theorem Tuple.regular (h : D.Tuple η V b U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hab : a < b) (hgap : ∀ t ∈ Set.Ico a b, t ∉ heights V (D.lo η) G.high) :
    ∃ W, ∃ hW : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → h.N s = hW.N s := by
  obtain ⟨L,hl,hlu,ht⟩ := h.upper H ha hab (fun t hz => hgap t ⟨hz.1.le,hz.2⟩)
  have ex (s : S) : ∃ C : Set (I → ℝ), C ⊆ L s ∧ (G.Statewise s → C = {D.v s}) ∧
      (¬ G.Statewise s → C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) ∧ L s = closure C := by
    by_cases hs : G.Statewise s
    · exact ⟨L s, subset_rfl, (hl s).1, fun hn => (hn hs).elim,
        by rw [(hl s).1 hs, closure_singleton]⟩
    obtain ⟨C,hc,hcl⟩ := H.generic.no_peak_single H.potential.smooth
      ((hl s).2 hs) (hgap _ ⟨le_rfl,hab⟩)
    exact ⟨C,hcl.symm ▸ subset_closure,fun hn => (hs hn).elim,fun _ => hc,hcl⟩
  choose W sub sol act eq using ex
  have hw : D.Tuple η V a W := fun s => ⟨sol s,act s⟩
  refine ⟨W,hw,fun s => (sub s).trans (hlu s),fun s hs => ?_⟩
  have hm := hw.outputs H ha hw.pick_mem s
  rw [ht _ (fun t => sub t (hw.pick_mem t)) _ hs, eq, allocation,
    hm.selected_closure ((hw s).2 hs)]
  rfl

theorem initial (H : G.Landscape D η c V)
    (ha : ∀ s, ∀ x ∈ D.box η s, V s x < a) :
    ∃ U, ∃ h : D.Tuple η V a U, ∀ s, ¬ G.Statewise s → h.N s = 1 := by
  let U := fun s => if G.Statewise s then {D.v s} else D.box η s
  have h : D.Tuple η V a U := by
    intro s
    refine ⟨fun hs => by simp [U,hs],fun hs => ?_⟩
    have eq : below (V s) (D.lo η s) (G.high s) a = D.box η s := by
      rw [below,← D.box_eq]
      exact Set.inter_eq_self_of_subset_left (fun x hx => ha s x hx)
    simp only [U,hs,↓reduceIte,eq,D.box_eq]
    have hx : D.lo η s ∈ Set.Icc (D.lo η s) (G.high s) :=
      ⟨le_rfl, fun i => (D.nondegenerate H.small.1.le s i).le⟩
    exact ⟨_,hx,(convex_Icc _ _).isPreconnected.connectedComponentIn hx⟩
  refine ⟨U,h,fun s hs => mapsTo.one ?_⟩
  intro x hx
  simp only [U,hs,↓reduceIte]
  exact (h.inputs h.pick_mem).output H.small.1.le hx

theorem eventually_initial (H : G.Landscape D η c V) :
    ∀ᶠ a : ℝ in atTop, ∃ U, ∃ h : D.Tuple η V a U, ∀ s, ¬ G.Statewise s → h.N s = 1 := by
  have h : ∀ᶠ a in atTop, ∀ s, ∀ x ∈ D.box η s, V s x < a := by
    rw [eventually_all]
    intro s
    obtain ⟨b,hb⟩ := ((D.box_compact η s).image (H.potential.smooth s).continuous).bddAbove
    exact (eventually_gt_atTop b).mono fun _ ha x hx => (hb (Set.mem_image_of_mem _ hx)).trans_lt ha
  exact h.mono (fun _ ha => initial H ha)

#print axioms Tuple.upper
#print axioms Tuple.regular
#print axioms eventually_initial
end Data
end UE.Game
