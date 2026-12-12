import UniformEquilibrium.TopGuardianCut

/-! States with the same maximal set of tight coordinates are closed
under the union of the retained arcs. A bottom class of that graph
keeps the original number of disjoint rows at every surviving state. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}

abbrev Menu (A : S → I → Type) := ∀ s, Finset (∀ i, Finset (A s i))

def trim (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (J : Menu A) : Menu A :=
  fun s => (J s).image (cut G m c s)

def Arc (G : Game A) (J : Menu A) (s t : S) :=
  ∃ M ∈ J s, ∃ a : Joint A s, (∀ i, a i ∈ M i) ∧ 0 < (G.move s a).mass t

def Separate (J : Menu A) (s : S) :=
  ∀ M ∈ J s, ∀ N ∈ J s, M ≠ N → Disjoint (rectangle M) (rectangle N)

structure Layer (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (J : Menu A) :
    Prop where
  ne : C.Nonempty
  rows : ∀ s ∈ C, (J s).Nonempty
  separate : ∀ s ∈ C, Separate J s
  contact : ∀ s ∈ C, ∀ M ∈ J s, Contact G m c C s M

structure Pruned (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S)
    (J : Menu A) (B : Finset S) (H : Finset I) : Prop where
  ne : B.Nonempty
  sub : B ⊆ C
  maximal : ∀ t ∈ C, (tight m c t).card ≤ H.card
  common : ∀ s ∈ B, tight m c s = H
  rows : ∀ s ∈ B, (trim G m c J s).Nonempty
  count : ∀ s ∈ B, (trim G m c J s).card = (J s).card
  separate : ∀ s ∈ B, Separate (trim G m c J) s
  retained : ∀ s ∈ B, ∀ M ∈ trim G m c J s, ∀ i, (M i).Nonempty
  stay : ∀ s ∈ B, ∀ t, Arc G (trim G m c J) s t → t ∈ B
  connect : ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (Arc G (trim G m c J)) s t

theorem Contact.target (R : Contact G m c C s M)
    (ha : ∀ i, a i ∈ cut G m c s M i) (ht : 0 < (G.move s a).mass t) :
    t ∈ C ∧ tight m c s ⊆ tight m c t := by
  have hc : ∀ i, a i ∈ M i := fun i => (mem_filter.mp (ha i)).1
  refine ⟨R.stay a hc t ht,?_⟩
  intro i hi
  have eq := (mem_filter.mp (ha i)).2 (mem_filter.mp hi).2 a hc rfl
  have hh : c i ≤ (G.move s a).mean (fun u => m u i) := (sub_eq_zero.mp eq).symm.le
  exact mem_filter.mpr ⟨mem_univ _,(G.move s a).at_ceiling hh
    (fun u hu => R.box u (R.stay a hc u hu) i) t ht⟩

theorem cut_sub : rectangle (cut G m c s M) ⊆ rectangle M :=
  fun _ hx i d hd => (mem_filter.mp (hx i d hd)).1

variable {J : Menu A}
namespace Layer
variable (L : Layer G m c C J)
include L

theorem target (hs : s ∈ C) (h : Arc G (trim G m c J) s t) :
    t ∈ C ∧ tight m c s ⊆ tight m c t := by
  obtain ⟨M,hM,a,ha,ht⟩ := h
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
  exact (L.contact _ hs N hN).target ha ht

theorem disjoint (hs : s ∈ C) : Separate (trim G m c J) s := by
  intro M hM N hN hne
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hM
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hN
  exact (L.separate _ hs _ hP _ hQ (fun e => hne (e ▸ rfl))).mono cut_sub cut_sub

variable [∀ s i, Nonempty (A s i)]

theorem count (hm : Converges G m) (hs : s ∈ C) : (trim G m c J s).card = (J s).card := by
  refine card_image_of_injOn ?_
  intro M hM N hN he
  by_contra hn
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice ((L.contact s hs M hM).retained hm)
  have hp := pure_mem ha
  have hq := hp
  rw [he] at hq
  exact Set.disjoint_left.mp (L.separate _ hs M hM N hN hn) (cut_sub hp) (cut_sub hq)

theorem prune (hm : Converges G m) : ∃ B H, Pruned G m c C J B H := by
  obtain ⟨r,hr,hmax⟩ := exists_max_image C (fun s => (tight m c s).card) L.ne
  let H := tight m c r
  let P := C.filter fun s => tight m c s = H
  let E (s t : S) := s ∈ P ∧ Arc G (trim G m c J) s t
  have closed (s t) (h : E s t) : t ∈ P := by
    obtain ⟨hs,he⟩ := mem_filter.mp h.1
    obtain ⟨ht,sub⟩ := L.target hs h.2
    rw [he] at sub
    exact mem_filter.mpr ⟨ht,(eq_of_subset_of_card_le sub (hmax t ht)).symm⟩
  obtain ⟨B,hne,hB,hstay,hcon⟩ := bottom_exists E closed
    (show P.Nonempty from ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩)
  have sub : B ⊆ C := hB.trans (filter_subset _ _)
  refine ⟨B,H,hne,sub,hmax,fun _ hs => (mem_filter.mp (hB hs)).2,
    fun _ hs => (L.rows _ (sub hs)).image _,fun _ hs => L.count hm (sub hs),
    fun _ hs => L.disjoint (sub hs),?_,fun _ hs t ht => hstay _ hs _ ⟨hB hs,ht⟩,?_⟩
  · intro s hs M hM i
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
    exact (L.contact _ (sub hs) _ hN).retained hm i
  · intro s hs t ht
    exact Relation.ReflTransGen.mono (fun _ _ h => h.2) s t (hcon s hs t ht)

#print axioms prune
end Layer
end UE.Game.Guardian
