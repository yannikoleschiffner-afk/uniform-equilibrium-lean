import UniformEquilibrium.AllocationOrdered

/-! Pool all eligible restricted-row witnesses over completions and all
member subsets. Each top row occurs at most once in the pool. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} 
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K : Finset S}
variable {M M' : ∀ i, Finset (A s i)} {C : Finset S} {k : I}
variable {α β : I → ℝ} {D' : ∀ i, Finset (A s i)}
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

variable (L : F.Switch R)

def poolRows (s : S) (X K : Finset S) :=
  (L.J s).filter fun M => ∃ A', L.Lower s X K M A'

def poolKeep (s : S) (X K : Finset S) (M : ∀ i, Finset (A s i)) :=
  if h : ∃ A', L.Lower s X K M A' then h.choose else ∅

theorem pool_mem (h : M ∈ L.poolRows s X K) : L.Lower s X K M (L.poolKeep s X K M) := by
  obtain ⟨_,he⟩ := Finset.mem_filter.mp h
  rw [poolKeep,dite_eq_left he]
  exact he.choose_spec

def pool : L.Offers where
  rows := L.poolRows
  keep := L.poolKeep
  valid := by
    intro s X K M _ kr _ _ hm
    have hh := (Finset.mem_filter.mp hm).1
    exact ⟨hh,(L.pool_mem hm).witness kr hh⟩

theorem supplies {Ob : (S → Set (I → ℝ)) → Finset S → Prop}
    (h : ∀ X ⊆ R, ∀ Y, ∀ hy : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y,
      (∀ s, ¬ G.Statewise s → 0 < hy.tuple.N s) → ∀ C ⊆ R, Ob Y C →
        ∀ s ∈ C, ∃ J ⊆ L.J s, hy.tuple.N s ≤ (J.card : ℝ) ∧
          ∀ M ∈ J, ∃ D' α, L.Restricted s M C D' ∧
            (∀ t ∈ C, Y t = Y s) ∧ Morse.Minima (Y s) α ∧
            (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
              ∀ x, Allowed G D.m (ceiling α η) s D' x → Strict D η Y α C s D' x) :
    L.Supplies L.pool Ob := by
  intro X hx Y hy hp C hc ho s hs
  obtain ⟨J,hj,hn,hr⟩ := h X hx Y hy hp C hc ho s hs
  refine hn.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro M hm
  obtain ⟨D',α,hd,he⟩ := hr _ hm
  exact Finset.mem_filter.mpr ⟨hj hm,(G.switchRow s L.e D').acts,
    C,Finset.Subset.refl _,hs,Y,D',α,hy,hd,rfl,he⟩

#print axioms supplies
end Phase.Switch
end UE.Game
