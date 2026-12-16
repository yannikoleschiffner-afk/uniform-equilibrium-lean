import UniformEquilibrium.AllocationPlan

/-! Restricted top rows for a binary switch. State-dependent action sets
are tagged only for the finite switching lemma. The overlap graph uses
the intersection of retained actions, not all actions of the top row. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K : Finset S}

namespace Phase.Switch
variable {L : F.Switch R}
open Switching Finset

structure Offers (L : F.Switch R) where
  rows : ∀ s, Finset S → Finset S → Finset (∀ i, Finset (A s i))
  keep : ∀ s, Finset S → Finset S → (∀ i, Finset (A s i)) → Finset (Σ t, Joint A t)
  valid : ∀ {s X K M}, X ⊆ R → K ⊆ R → s ∈ K → (Disjoint K X ∨ K ⊆ X) →
    M ∈ rows s X K → M ∈ L.J s ∧ (G.switchRow s L.e M).Witness X K (keep s X K M)

namespace Offers

variable (O : L.Offers)

def arc (X Y E K : Finset S) (s t : S) : Prop :=
  ∃ M ∈ O.rows s X E ∩ O.rows s Y K, ∃ d ∈ O.keep s X E M ∩ O.keep s Y K M,
    G.destination d = t

/-- Pairing exclusion need only be shown on a sink for the retained graph. -/
def Pairing : Prop :=
  ∀ {X Y E K : Finset S}, Y ⊆ R → X ⊆ Y → E ⊆ Y \ X → K ⊆ Y \ X →
    ∀ C ⊆ E ∩ K, Switching.Bottom (O.arc X Y E K) C →
      ∃ s ∈ C, ((O.rows s X E ∩ O.rows s Y K).card : ℝ) < n s

theorem overlap (pair : O.Pairing) (yr : Y ⊆ R) (xy : X ⊆ Y)
    (ey : E ⊆ Y \ X) (ky : K ⊆ Y \ X) (h : (E ∩ K).Nonempty) :
    ∃ s ∈ E ∩ K, ((O.rows s X E ∩ O.rows s Y K).card : ℝ) < n s := by
  obtain ⟨eyn,ex⟩ := subset_sdiff.mp ey
  obtain ⟨kyn,_⟩ := subset_sdiff.mp ky
  have closed : ClosedUnder (O.arc X Y E K) (E ∩ K) := by
    rintro s hs t ⟨M,hm,d,hd,rfl⟩
    obtain ⟨se,sk⟩ := mem_inter.mp hs
    obtain ⟨ml,mh⟩ := mem_inter.mp hm
    have low := (O.valid (xy.trans yr) (eyn.trans yr) se (.inl ex) ml).2
    have high := (O.valid yr (kyn.trans yr) sk (.inr kyn) mh).2
    exact ((G.switchRow _ _ _).retained ey ky low high).2.2 d hd
  obtain ⟨C,hc,hb⟩ := bottom_exists _ h closed
  obtain ⟨s,hs,hsmall⟩ := pair yr xy ey ky C hc hb
  exact ⟨s,hc hs,hsmall⟩

abbrev Tag (A : S → I → Type) := Σ s, ∀ i, Finset (A s i)

def tag (s : S) (J : Finset (∀ i, Finset (A s i))) : Finset (Tag A) :=
  J.image (Sigma.mk s)

omit [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] in
theorem card_tag (s : S) (J : Finset (∀ i, Finset (A s i))) : (tag s J).card = J.card :=
  card_image_of_injective _ fun _ _ he => eq_of_heq (Sigma.mk.inj he).2

omit [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] in
theorem tag_inter (s : S) (J M : Finset (∀ i, Finset (A s i))) :
    tag s J ∩ tag s M = tag s (J ∩ M) := by
  exact (Finset.image_inter _ _ (fun _ _ he => eq_of_heq (Sigma.mk.inj he).2)).symm

def counts (L : F.Switch R) (s : S) (X : Finset S) : Finset (Tag A) :=
  if s ∈ R then tag s ((L.J s).filter fun M => (G.switchRow s L.e M).One X) else ∅

def supplied (s : S) (X E : Finset S) : Finset (Tag A) :=
  if X ⊆ R ∧ E ⊆ R then tag s (O.rows s X E) else ∅

def data (pair : O.Pairing) : Switching.Data S (Tag A) where
  N s := if s ∈ R then n s else 1
  p s := if s ∈ R then L.q s else 0
  rows := counts L
  mono := by
    intro s X Y xy
    unfold counts
    split
    · apply image_mono
      intro M hm
      obtain ⟨hm,hh⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm,(G.switchRow s L.e M).mono xy hh⟩
    exact subset_rfl
  lo := O.supplied
  hi := O.supplied
  forceLo := by
    intro s X E se ex p hp
    unfold supplied at hp
    split at hp
    · next h =>
      have sr := h.2 se
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨hj,hw⟩ := O.valid h.1 h.2 se (.inl ex) hm
      obtain ⟨yes,no⟩ := (G.switchRow s L.e M).force_zero ex hw
      simp only [counts,sr,↓reduceIte,tag,Finset.mem_sdiff,mem_image,mem_filter]
      refine ⟨⟨M,⟨hj,yes⟩,rfl⟩,?_⟩
      rintro ⟨M',⟨_,bad⟩,eq⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj eq).2
      exact no bad
    exact (notMem_empty _ hp).elim
  forceHi := by
    intro s Y K sk ky p hp
    unfold supplied at hp
    split at hp
    · next h =>
      have sr := h.2 sk
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨hj,hw⟩ := O.valid h.1 h.2 sk (.inr ky) hm
      obtain ⟨yes,no⟩ := (G.switchRow s L.e M).force_one ky hw
      simp only [counts,sr,↓reduceIte,tag,Finset.mem_sdiff,mem_image,mem_filter]
      refine ⟨⟨M,⟨hj,yes⟩,rfl⟩,?_⟩
      rintro ⟨M',⟨_,bad⟩,eq⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj eq).2
      exact no bad
    exact (notMem_empty _ hp).elim
  overlap := by
    intro X Y E K xy ey ky h
    by_cases yr : Y ⊆ R
    · have er := (subset_sdiff.mp ey).1.trans yr
      have kr := (subset_sdiff.mp ky).1.trans yr
      obtain ⟨s,hs,hh⟩ := O.overlap pair yr xy ey ky h
      refine ⟨s,hs,?_⟩
      simp only [supplied,xy.trans yr,yr,er,kr,er (mem_inter.mp hs).1,
        and_self,↓reduceIte,tag_inter,card_tag]
      exact hh
    obtain ⟨s,hs⟩ := h
    refine ⟨s,hs,?_⟩
    have zero : O.supplied s Y K = ∅ := by simp [supplied,yr]
    rw [zero,inter_empty,card_empty,Nat.cast_zero]
    split
    · exact F.event.pos _ (F.unsolved _ (L.block.sub ‹_›))
    exact zero_lt_one

theorem select (pair : O.Pairing) :
    ∃ X ⊆ R, (∀ s ∈ R, 0 < L.value s X) ∧
      ∀ K ⊆ R, K.Nonempty → (Disjoint K X ∨ K ⊆ X) →
        ∃ s ∈ K, ((O.rows s X K).card : ℝ) < L.value s X := by
  obtain ⟨X,hlo,hhi,hpos⟩ := (O.data pair).binary
  have xr : X ⊆ R := by
    intro s hs
    by_contra hn
    have bad := hpos s
    simp [Switching.Data.selected,hs,Switching.Data.J,data,counts,hn] at bad
  have j (s) (hs : s ∈ R) : (O.data pair).J s X = L.rowValue s X := by
    simp [Switching.Data.J,data,counts,hs,card_tag,rowValue,switchCount]
  refine ⟨X,xr,fun s hs => ?_,fun K kr ne hk => ?_⟩
  · have hh := hpos s
    rw [Switching.Data.selected,j s hs] at hh
    simpa only [data,hs,↓reduceIte,value] using hh
  rcases hk with dis | kx
  · obtain ⟨s,hs,hh⟩ := hlo K dis ne
    rw [j s (kr hs)] at hh
    refine ⟨s,hs,?_⟩
    simpa only [data,kr hs,supplied,xr,kr,and_self,↓reduceIte,card_tag,
      value,disjoint_left.mp dis hs] using hh
  obtain ⟨s,hs,hh⟩ := hhi K kx ne
  rw [j s (kr hs)] at hh
  refine ⟨s,hs,?_⟩
  simpa only [data,supplied,xr,kr,and_self,↓reduceIte,card_tag,value,kx hs] using hh

#print axioms select
end Offers
end Phase.Switch
end UE.Game
