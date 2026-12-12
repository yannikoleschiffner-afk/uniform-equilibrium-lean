import UniformEquilibrium.AllocationTransient
import UniformEquilibrium.IndexRectangle

/-! Continuation on any clopen part of the ordinary equilibrium graph,
including what remains after isolating the top rectangles. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {Q Z : Set (S → I → ℝ)}
variable {B F : (S → I → ℝ) → Set (Mix A s)}

def rest (G : Game A) (s : S) (B : (S → I → ℝ) → Set (Mix A s))
    (v : S → I → ℝ) : Set (Mix A s) := eqSet (G.ordinary s v) \ B v

structure Piece (G : Game A) (s : S) (Q : Set (S → I → ℝ))
    (B : (S → I → ℝ) → Set (Mix A s)) : Prop where
  sub : ∀ v ∈ Q, B v ⊆ eqSet (G.ordinary s v)
  closed : ∀ {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ},
    Continuous w → (∀ p, w p ∈ Q) → IsClosed {q : P × Mix A s | q.2 ∈ B (w q.1)}
  other : ∀ {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ},
    Continuous w → (∀ p, w p ∈ Q) → IsClosed {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)}

namespace Piece
omit [∀ s i, Nonempty (A s i)] in
theorem shrink (h : G.Piece s Q B) (hz : Z ⊆ Q) : G.Piece s Z B where
  sub v hv := h.sub v (hz hv)
  closed hw hm := h.closed hw (fun p => hz (hm p))
  other hw hm := h.other hw (fun p => hz (hm p))

omit [∀ s i, Nonempty (A s i)] in
theorem compl (h : G.Piece s Q B) : G.Piece s Q (G.rest s B) where
  sub _ _ _ hx := hx.1
  closed hw hm := h.other hw hm
  other := by
    intro P _ w hw hm
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (G.rest s B) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ B (w q.1)} := by
      ext q
      exact ⟨fun hx => by_contra (fun hn => hx.2 ⟨hx.1,hn⟩),
        fun hx => ⟨h.sub _ (hm _) hx,fun hn => hn.2 hx⟩⟩
    rw [eq]
    exact h.closed hw hm

omit [∀ s i, Nonempty (A s i)] in
theorem union (h : G.Piece s Q B) (hf : G.Piece s Q F) :
    G.Piece s Q (fun v => B v ∪ F v) where
  sub v hv := Set.union_subset (h.sub v hv) (hf.sub v hv)
  closed hw hm := (h.closed hw hm).union (hf.closed hw hm)
  other := by
    intro P _ w hw hm
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (fun v => B v ∪ F v) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)} ∩
          {q : P × Mix A s | q.2 ∈ G.rest s F (w q.1)} := by
      ext q
      simp only [rest, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,Set.mem_inter_iff]
      tauto
    rw [eq]
    exact (h.other hw hm).inter (hf.other hw hm)

theorem empty (G : Game A) (s : S) (Q : Set (S → I → ℝ)) :
    G.Piece s Q (fun _ => ∅) where
  sub _ _ := Set.empty_subset _
  closed := by intros; simp
  other := by
    intro P _ w hw hm
    simp only [rest, Set.sdiff_empty]
    exact (G.isClosed_ordinary s).preimage ((hw.comp continuous_fst).prodMk continuous_snd)

omit [∀ s i, Nonempty (A s i)] in
theorem isolated (h : G.Piece s Q B) (hu : u ∈ Q) :
    Isolated (G.ordinary s u) (B u) := by
  have hc : Continuous (fun x : Mix A s => ((),x)) := continuous_const.prodMk continuous_id
  exact ⟨h.sub _ hu, (h.closed continuous_const (fun _ => hu)).preimage hc,
    (h.other continuous_const (fun _ => hu)).preimage hc⟩

theorem stable (h : G.Piece s Q B) (hu : u ∈ Q) :
    ∀ᶠ v in 𝓝 u, v ∈ Q → ind (G.ordinary s v) (B v) = ind (G.ordinary s u) (B u) := by
  rw [← eventually_nhdsWithin_iff, nhdsWithin_eq_map_subtypeVal hu,eventually_map]
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_locally_constant (G := fun t : Q => G.ordinary s t.val)
    (B := fun t => B t.val) hc (fun t => h.sub _ t.property)
    (h.closed continuous_subtypeVal (fun t => t.property))
    (h.other continuous_subtypeVal (fun t => t.property)) ⟨u,hu⟩

variable {f : (I → ℝ) → ℝ} {l r : I → ℝ}

theorem strict (h : G.Piece s Q B) (hu : u ∈ Q) (hf : Continuous f)
    (hlt : ∀ x ∈ B u, f (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, v ∈ Q → ∀ x ∈ B v, f (G.output v x) < a := by
  rw [← eventually_nhdsWithin_iff, nhdsWithin_eq_map_subtypeVal hu,eventually_map]
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hc := (hf.comp (G.continuous_output s)).comp hw
  simp only [Function.comp_def] at hc
  let p : Q := ⟨u,hu⟩
  have hh : ∀ᶠ v in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), x ∈ B v.val →
      f (G.output v.val x) < a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (v : Q) x => x ∈ B v.val → f (G.output v.val x) < a) ?_
    intro x _
    by_cases hx : x ∈ B u
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hlt x hx))] with q hq
      exact fun _ => hq
    · have he := h.closed (w := fun t : Q => t.val) continuous_subtypeVal (fun t => t.property)
      filter_upwards [he.isOpen_compl.mem_nhds (show (p,x) ∈ _ from hx)] with q hq
      exact fun hy => (hq hy).elim
  exact hh.mono (fun _ hv x => hv x (Set.mem_univ _))

omit [∀ s i, Nonempty (A s i)] in
theorem cut (h : G.Piece s Q B) (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (hm : ∀ v ∈ Q, ∀ x ∈ B v, G.output v x ∈ below f l r a) :
    G.Piece s Q (fun v => B v ∩ G.output v ⁻¹' C) where
  sub v hv _ hx := h.sub _ hv hx.1
  closed := by
    intro P _ w hw hq
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have ho := (G.continuous_output s).comp hc
    simp only [Function.comp_def] at ho
    have eq : {q : P × Mix A s | q.2 ∈ B (w q.1) ∩ G.output (w q.1) ⁻¹' C} =
        {q | q.2 ∈ B (w q.1)} ∩ (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure C := by
      ext q
      exact ⟨fun hx => ⟨hx.1,subset_closure hx.2⟩,
        fun hx => ⟨hx.1,part_mem_of_closure hp (hm _ (hq _) _ hx.1) hx.2⟩⟩
    rw [eq]
    exact (h.closed hw hq).inter (isClosed_closure.preimage ho)
  other := by
    intro P _ w hw hq
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have ho := (G.continuous_output s).comp hc
    simp only [Function.comp_def] at ho
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (fun v => B v ∩ G.output v ⁻¹' C) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)} ∪
          ({q | q.2 ∈ B (w q.1)} ∩ (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹'
            closure (below f l r a \ C)) := by
      ext q
      constructor
      · intro hx
        by_cases hb : q.2 ∈ B (w q.1)
        · exact Or.inr ⟨hb,subset_closure ⟨hm _ (hq _) _ hb,fun hy => hx.2 ⟨hb,hy⟩⟩⟩
        exact Or.inl ⟨hx.1,hb⟩
      rintro (⟨hx,hn⟩ | ⟨hx,hz⟩)
      · exact ⟨hx,fun hy => hn hy.1⟩
      refine ⟨h.sub _ (hq _) hx,fun hy => ?_⟩
      obtain ⟨O,hO,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hy.2)
      obtain ⟨z,hzo,hzt,hzn⟩ := mem_closure_iff_nhds.mp hz O hO
      exact hzn (hs ⟨hzo,hzt.1⟩)
    rw [eq]
    exact (h.other hw hq).union ((h.closed hw hq).inter (isClosed_closure.preimage ho))

#print axioms stable
#print axioms strict
#print axioms cut
end Piece
end UE.Game
