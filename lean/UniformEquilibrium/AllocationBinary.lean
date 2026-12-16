import UniformEquilibrium.AllocationGroups
import UniformEquilibrium.RectangleData

/-! The two sides of a saddle get a constant non-top offset and the
number of disjoint top rectangles directed to that side. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}

namespace Block

omit [∀ s i, Nonempty (A s i)] in
theorem Rect.confined (h : B.Rect s e M) : G.confines s M u :=
  fun x hx i d => (h.best x hx i d).mpr

theorem Rect.one (h : B.Rect s e M) : ind (G.ordinary s u) (G.group s M u) = 1 := by
  obtain ⟨hi,hv⟩ := rectangle_index (G.ordinary_continuous s u) h.ne h.best
  rw [group, Set.inter_eq_self_of_subset_right hi.1,hv]

omit [∀ s i, Nonempty (A s i)] in
theorem Family.strict (h : B.Family s e J) :
    ∀ x ∈ G.rest s (G.groups s J) u, V s (G.output u x) < a := by
  intro x hx
  have hh := B.land.potential.closed B.land.small.1.le B.land.small.2.le B.inputs hx.1
    B.height B.toPending.inputs_le
  refine lt_of_le_of_ne hh.1 fun he => ?_
  obtain ⟨M,hm,hx'⟩ := (h.2.2 x hx.1).mp he
  exact hx.2 ⟨M,hm,hx.1,hx'⟩

theorem Family.neighborhood (h : B.Family s e J) :
    ∃ Q : Set (S → I → ℝ), u ∈ Q ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → v ∈ Q) ∧
      (∀ v ∈ Q, ∀ M ∈ J, G.confines s M v) ∧
      (∀ v ∈ Q, ∀ M ∈ J, ind (G.ordinary s v) (G.group s M v) = 1) ∧
      (∀ v ∈ Q, ∀ x ∈ G.rest s (G.groups s J) v, G.output v x ∈
        below (V s) (D.lo η s) (G.high s) a) := by
  let Z := {v | ∀ M ∈ J, G.confines s M v}
  have hu : u ∈ Z := fun _ hm => (h.1 _ hm).confined
  have hz : ∀ᶠ v in 𝓝 u, v ∈ Z :=
    (eventually_all_finset J).mpr fun _ hm => (h.1 _ hm).confined.eventually
  have hp := piece_groups (Q := Z) (J := J) (G := G) (s := s) (fun _ hv => hv)
  have he : ∀ᶠ v in 𝓝 u, ∀ M ∈ J, v ∈ Z → ind (G.ordinary s v) (G.group s M v) = 1 := by
    refine (eventually_all_finset J).mpr fun M hm => ?_
    have ht := piece_group (Q := Z) (M := M) (G := G) (s := s) (fun _ hv => hv M hm)
    filter_upwards [ht.stable hu] with v hv hv'
    exact (hv hv').trans (h.1 _ hm).one
  let Q := {v | v ∈ Z ∧ D.Inputs η v ∧ (∀ M ∈ J, ind (G.ordinary s v) (G.group s M v) = 1) ∧
    ∀ x ∈ G.rest s (G.groups s J) v, V s (G.output v x) < a}
  refine ⟨Q,⟨hu,B.inputs,fun M hm => (h.1 _ hm).one,h.strict⟩,?_,fun _ hv => hv.1,
    fun _ hv => hv.2.2.1,fun v hv x hx => ?_⟩
  · filter_upwards [hz,he,hp.compl.strict hu (B.land.potential.smooth s).continuous h.strict]
      with v hv hi hl hw
    exact ⟨hv,hw,fun M hm => hi M hm hv,hl hv⟩
  exact ⟨D.box_eq η s ▸ hv.2.1.output B.land.small.1.le hx.1,hv.2.2.2 _ hx⟩

/-- The non-top part splits by incoming label, while every top group counts once. -/
theorem Family.allocated (h : B.Family s e J)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hne : C ≠ L) (hw : w ∈ closure C) :
    ∃ p : ℝ, ∀ᶠ v in 𝓝 u, D.Inputs η v → ∀ K ⊆ J,
      (∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ if M ∈ K then C else L) →
      G.allocation s v C = p + (K.card : ℝ) ∧
      G.allocation s v L = G.allocation s u (closure C ∪ closure L) - (p + (K.card : ℝ)) := by
  obtain ⟨Q,hq,hn,hf,hi,ho⟩ := h.neighborhood
  let W := G.rest s (G.groups s J)
  let Y (C : Set (I → ℝ)) (v : S → I → ℝ) : Set (Mix A s) :=
    W v ∩ (fun x : Mix A s => G.output v x) ⁻¹' C
  have hp : G.Piece s Q W := (piece_groups hf).compl
  have pc : G.Piece s Q (Y C) := hp.cut (B.land.potential.smooth s).continuous hc ho
  have pl : G.Piece s Q (Y L) := hp.cut (B.land.potential.smooth s).continuous hl ho
  have dis (v) : Disjoint (Y C v) (Y L v) :=
    Set.disjoint_left.mpr fun _ hx hy => hne (part_eq_of_meet hc hl hx.2 hy.2)
  have dg (v) (A : Set (I → ℝ)) (K) (hk : K ⊆ J) : Disjoint (Y A v) (G.groups s K v) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨M,hm,hx'⟩
    exact hx.1.2 ⟨M,hk hm,hx'⟩
  have pg (K) (hk : K ⊆ J) : G.Piece s Q (G.groups s K) :=
    piece_groups (fun _ hv M hm => hf _ hv M (hk hm))
  have sg (v) (hv : v ∈ Q) (K) (hk : K ⊆ J) :
      ind (G.ordinary s v) (G.groups s K v) = (K.card : ℝ) :=
    groups_index (fun M hm => hf _ hv M (hk hm))
      (fun M hm N hn => h.2.1 M (hk hm) N (hk hn)) (fun M hm => hi _ hv M (hk hm))
  have eq : G.selected s u (closure C ∪ closure L) = (Y C u ∪ Y L u) ∪ G.groups s J u := by
    ext x
    constructor
    · intro hx
      by_cases hg : x ∈ G.groups s J u
      · exact Or.inr hg
      have hy : x ∈ W u := ⟨hx.1,hg⟩
      rcases hx.2 with hc' | hl'
      · exact Or.inl (Or.inl ⟨hy, part_mem_of_closure hc (ho _ hq x hy) hc'⟩)
      exact Or.inl (Or.inr ⟨hy,part_mem_of_closure hl (ho _ hq x hy) hl'⟩)
    rintro ((hx | hx) | ⟨M,hm,hx⟩)
    · exact ⟨hx.1.1,Or.inl (subset_closure hx.2)⟩
    · exact ⟨hx.1.1,Or.inr (subset_closure hx.2)⟩
    have stay := ((h.1 M hm).play _ hx.2).1
    have he : G.output u x = w := by
      funext i
      exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
        (fun t ht => by rw [B.fixed t (B.sub (stay t ht))])).trans ((transition G x).const _)
    exact ⟨hx.1,Or.inl (he.symm ▸ hw)⟩
  let p := ind (G.ordinary s u) (Y C u)
  let q := ind (G.ordinary s u) (Y L u)
  have total : G.allocation s u (closure C ∪ closure L) = p + q + (J.card : ℝ) := by
    rw [allocation,eq,ind_union (G.ordinary_continuous s u) ((pc.union pl).isolated hq)
      ((pg J subset_rfl).isolated hq) (Disjoint.union_left (dg _ C J subset_rfl)
        (dg _ L J subset_rfl)),ind_union (G.ordinary_continuous s u)
      (pc.isolated hq) (pl.isolated hq) (dis u),sg _ hq _ subset_rfl]
  refine ⟨p,?_⟩
  filter_upwards [hn,pc.stable hq,pl.stable hq] with v hv hpc hpl hv' K hk ht
  have hm := hv hv'
  have side {M x} (hh : M ∈ J) (hx : x ∈ G.group s M v) :
      (G.output v x ∈ C ↔ M ∈ K) ∧ (G.output v x ∈ L ↔ M ∉ K) := by
    have hh' := ht _ hh _ hx
    by_cases hmk : M ∈ K
    · simp [hmk] at hh' ⊢
      exact ⟨hh',fun hh'' => hne (part_eq_of_meet hc hl hh' hh'')⟩
    simp [hmk] at hh' ⊢
    exact ⟨fun hh'' => hne (part_eq_of_meet hc hl hh'' hh'),hh'⟩

  have alloc (A : Set (I → ℝ)) (F) (hF : F ⊆ J) (pa : G.Piece s Q (Y A))
      (hs : ∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ A ↔ M ∈ F) :
      G.allocation s v A = ind (G.ordinary s v) (Y A v) + (F.card : ℝ) := by
    have hg : G.selected s v A = Y A v ∪ G.groups s F v := by
      ext x
      constructor
      · intro hx
        by_cases hmem : x ∈ G.groups s J v
        · obtain ⟨M,hh,hy⟩ := hmem
          exact Or.inr ⟨M,(hs _ hh _ hy).mp hx.2,hy⟩
        exact Or.inl ⟨⟨hx.1,hmem⟩,hx.2⟩
      rintro (hx | ⟨M,hh,hy⟩)
      · exact ⟨hx.1.1,hx.2⟩
      exact ⟨hy.1,(hs _ (hF hh) _ hy).mpr hh⟩
    rw [allocation,hg,ind_union (G.ordinary_continuous s v) (pa.isolated hm)
      ((pg F hF).isolated hm) (dg _ A F hF),sg _ hm F hF]
  rw [alloc C K hk pc (fun _ hh _ hx => (side hh hx).1),hpc hm,
    alloc L (J \ K) Finset.sdiff_subset pl (fun M hh _ hx => by
      simp only [Finset.mem_sdiff,hh,true_and]; exact (side hh hx).2),
    hpl hm,total,Finset.card_sdiff_of_subset hk,Nat.cast_sub (Finset.card_le_card hk)]
  change p + _ = _ ∧ q + _ = _
  constructor
  · rfl
  · ring

#print axioms Family.allocated
end Block
end UE.Game
