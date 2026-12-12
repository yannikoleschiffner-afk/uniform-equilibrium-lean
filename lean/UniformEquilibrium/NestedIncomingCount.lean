import UniformEquilibrium.NestedIncomingLift
import UniformEquilibrium.AllocationRestriction

/-! Count the top rectangles supplied by the cutoff indices. A single
finite subfamily contributes cofinally, so each fixed protective
distribution in each retained row has a strict exterior witness. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

variable {R : Finset S} {J : Finset (∀ i, Finset (A s i))} {r : ℝ}

theorem Incoming.count (h : Incoming D η Y α C L scope label y)
    (land : Landscape D η c V) (tu : D.Tuple η V a Y) (hs : s ∈ C)
    (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (test : L.Passes G C s) (num : L.Carries G C s r)
    (wall : ∀ M ∈ J, Saddle.Wall G C s M)
    (disj : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (lim : ∀ x, L.Accumulates G C s x → ∃ M ∈ J, x ∈ rectangle M) :
    ∃ K ⊆ J, r ≤ (K.card : ℝ) ∧ ∀ M ∈ K,
      (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Guardian.Strict D η Y α C s M z := by
  have he : ∀ᶠ q : ℝ in 𝓝[>] 0, ∃ K ⊆ J, r ≤ (K.card : ℝ) ∧ ∃ hq,
      ∀ M ∈ K, (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict (L.game q hq) G s M z := by
    filter_upwards [test,num,Scheme.cover wall lim,self_mem_nhdsWithin] with q ht hn hc hp
    have hq : 0 < q := hp
    have sound := h.ok.sound hq
    obtain ⟨K,hK,eq,good⟩ := Saddle.count sound (sound.loss (ht hq)) hs
      (D.floors.converges D.caps) box wall disj (hc hq)
    exact ⟨K,hK,(hn hq).trans_eq eq,hq,good⟩
  obtain ⟨K,hK⟩ := frequently_exists.mp he.frequently
  obtain ⟨q,hsub,hnum,hq,good⟩ := hK.exists
  refine ⟨K,hsub,hnum,fun M hm => ⟨(good M hm).1,fun z hz => ?_⟩⟩
  refine h.strict ((wall M (hsub hm)).stays hz.1) land tu (hK.mono ?_)
  rintro q ⟨_,_,hq,good⟩
  exact ⟨hq,(good M hm).2 z hz⟩

theorem HasIncoming.count (ha : HasIncoming D η V a Y C)
    (L : F.Switch R) (tu : Completion D η V a U H W Y)
    (cr : C ⊆ R) (hs : s ∈ C) :
    ∃ J ⊆ L.J s, tu.tuple.N s ≤ (J.card : ℝ) ∧
      ∀ M ∈ J, ∃ D' α, L.Restricted s M C D' ∧ Morse.Minima (Y s) α ∧
        (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
          ∀ x, Allowed G D.m (ceiling α η) s D' x → Guardian.Strict D η Y α C s D' x := by
  obtain ⟨_,α,T,scope,label,y,h,mins,comm,tests⟩ := ha
  have ch := cr.trans L.block.sub
  have reg : Region D η c V C α := by
    refine comm.region F.land (fun t ht => F.unsolved t (ch ht)) ?_
    intro t ht
    rw [Data.box_eq]
    exact (mins t ht).bounds (fun x hx =>
      (part_subset ((tu.tuple t).2 (F.unsolved t (ch ht))) hx).1)
  have box (t) (ht : t ∈ C) (i) : D.m t i ≤ ceiling α η i :=
    sub_le_iff_le_add.mp (reg.box t ht i).1
  let B := (L.J s).filter fun M => L.hits s M C
  let f := fun M => L.restrict s M C
  have val (M) (hm : M ∈ B) : M ∈ L.J s ∧ L.Restricted s M C (f M) :=
    ⟨(mem_filter.mp hm).1,L.restricted (cr hs) (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩
  have wall (N) (hn : N ∈ B.image f) : Saddle.Wall G C s N := by
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hn
    exact (val M hm).2.wall (cr hs) (val M hm).1 ch
  have disj : ∀ M ∈ B.image f, ∀ N ∈ B.image f, M ≠ N → Disjoint (rectangle M) (rectangle N) := by
    intro M hm N hn ne
    obtain ⟨m,h₁,rfl⟩ := mem_image.mp hm
    obtain ⟨n,h₂,rfl⟩ := mem_image.mp hn
    have hd := (L.fam s (cr hs)).2.1 m (val m h₁).1 n (val n h₂).1 (fun e => ne (congrArg f e))
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact Set.disjoint_left.mp hd (show z ∈ rectangle m from
      fun i d hp => (val m h₁).2.sub i (hz i d hp)) (show z ∈ rectangle n from
      fun i d hp => (val n h₂).2.sub i (hz' i d hp))
  have lim (x : Mix A s) (hx : T.Accumulates G C s x) : ∃ M ∈ B.image f, x ∈ rectangle M := by
    have eq := h.lift F tu ch reg mins hs hx
    have st := (h.safe hx).1
    obtain ⟨M,hm,hM⟩ := ((L.fam s (cr hs)).2.2 x eq).mp
      ((F.top_iff (ch hs) eq).mpr (st.mono ch))
    have hr := L.restrict_stays (cr hs) hm hM st
    exact ⟨f M,mem_image_of_mem f (mem_filter.mpr ⟨hm,hr.1⟩),hr.2⟩
  obtain ⟨K,hK,hnum,good⟩ := h.count F.land tu.tuple hs box (tests s hs).1 (tests s hs).2 wall disj lim
  let J := B.filter fun M => f M ∈ K
  refine ⟨J,fun _ hm => (val _ (mem_filter.mp hm).1).1,hnum.trans ?_,?_⟩
  · have sub : K ⊆ J.image f := by
      intro N hn
      obtain ⟨M,hm,rfl⟩ := mem_image.mp (hK hn)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hm,hn⟩)
    exact Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
  intro M hm
  obtain ⟨hb,hk⟩ := mem_filter.mp hm
  exact ⟨f M,α,(val M hb).2,mins s hs,good _ hk⟩

#print axioms HasIncoming.count
end UE.Game.Nested
