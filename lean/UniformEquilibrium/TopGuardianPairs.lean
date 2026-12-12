import UniformEquilibrium.AllocationLower
import UniformEquilibrium.TopGuardianTransfer

/-! A sink of the paired graph is monochrome on each side separately.
For each repeated offer, the low restriction is precisely the intersection
of the retained corner sets. -/
noncomputable section
namespace UE.Game.Phase.Switch.Offers
open Filter Topology Discounted Index Occupation Morse Finset Guardian
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {H R : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K C : Finset S}
variable {L : F.Switch R} {O : L.Offers} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {z : Joint A s}

def Certified (O : L.Offers) : Prop :=
  ∀ {s X K M}, X ⊆ R → K ⊆ R → s ∈ K → (Disjoint K X ∨ K ⊆ X) →
    M ∈ O.rows s X K → L.Lower s X K M (O.keep s X K M)

def both (O : L.Offers) (X Y E K : Finset S) (s : S) :=
  O.rows s X E ∩ O.rows s Y K

def retained (O : L.Offers) (X Y E K : Finset S) (s : S) (M : ∀ i, Finset (A s i)) :=
  O.keep s X E M ∩ O.keep s Y K M

def row (O : L.Offers) (X Y E K : Finset S) (s : S) (M : ∀ i, Finset (A s i))
    (i : I) := (univ.filter fun z : Joint A s =>
      Sigma.mk s z ∈ O.retained X Y E K s M).image (fun z => z i)

def menu (O : L.Offers) (X Y E K : Finset S) : Guardian.Menu A :=
  fun s => (O.both X Y E K s).image (O.row X Y E K s)

structure Pair (O : L.Offers) (X Y E K C : Finset S) : Prop where
  certified : O.Certified
  yr : Y ⊆ R
  xy : X ⊆ Y
  ey : E ⊆ Y \ X
  ky : K ⊆ Y \ X
  sub : C ⊆ E ∩ K
  bottom : Switching.Bottom (O.arc X Y E K) C

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem er : E ⊆ R := (subset_sdiff.mp P.ey).1.trans P.yr
theorem kr : K ⊆ R := (subset_sdiff.mp P.ky).1.trans P.yr
theorem cr : C ⊆ R := fun _ h => P.er (mem_inter.mp (P.sub h)).1
theorem active (s : S) (hs : s ∈ C) : ¬ G.Statewise s :=
  F.unsolved _ (L.block.sub (P.cr hs))

theorem left (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.Lower s X E M (O.keep s X E M) :=
  P.certified (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) (mem_inter.mp hM).1

theorem right (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.Lower s Y K M (O.keep s Y K M) :=
  P.certified P.yr P.kr (mem_inter.mp (P.sub hs)).2
    (.inr (subset_sdiff.mp P.ky).1) (mem_inter.mp hM).2

theorem member (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) : M ∈ L.J s :=
  (O.valid (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) (mem_inter.mp hM).1).1

theorem top (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.block.Rect s L.e M := (L.fam s (P.cr hs)).1 _ (P.member hs hM)

theorem low (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    (O.retained X Y E K s M).Nonempty ∧
      O.retained X Y E K s M = if (G.switchRow s L.e M).highOne then
        O.keep s X E M else O.keep s Y K M := by
  obtain ⟨hl,hr⟩ := mem_inter.mp hM
  have l := (O.valid (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) hl).2
  have r := (O.valid P.yr P.kr (mem_inter.mp (P.sub hs)).2
    (.inr (subset_sdiff.mp P.ky).1) hr).2
  obtain ⟨h,e,_⟩ := (G.switchRow s L.e M).retained P.ey P.ky l r
  exact ⟨h,e⟩

theorem along (hs : s ∈ C) (ht : O.arc X Y E K s t) :
    L.neg t = L.neg s ∧ L.pos t = L.pos s := by
  have ht' := P.bottom.2.1 s hs t ht
  obtain ⟨M,hM,d,hd,rfl⟩ := ht
  obtain ⟨B,hB,_,W₀,M₀,_,h₀,r₀,e₀,same₀,_⟩ := P.left hs hM
  obtain ⟨T,hT,_,W₁,M₁,_,h₁,r₁,e₁,same₁,_⟩ := P.right hs hM
  have hl := (mem_inter.mp hd).1
  have hr := (mem_inter.mp hd).2
  rw [e₀] at hl
  rw [e₁] at hr
  obtain ⟨z,hz,rfl⟩ := (G.switch_acts _ _ _).mp hl
  obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp hr
  have eq : v = z := eq_of_heq (Sigma.mk.inj he).2
  subst v
  have hb := (r₀.corners _ |>.mp hz).2
  have hc := (r₁.corners _ |>.mp hv).2
  have l := same₀ _ hb
  have r := same₁ _ hc
  rw [h₀.chose (P.cr ht'),h₀.chose (P.cr hs)] at l
  rw [h₁.chose (P.cr ht'),h₁.chose (P.cr hs)] at r
  have e (u : S) (hu : u ∈ C) := mem_sdiff.mp (P.ey (mem_inter.mp (P.sub hu)).1)
  exact ⟨by simpa only [side,(e _ hs).2,(e _ ht').2,↓reduceIte] using l,
    by simpa only [side,(e _ hs).1,(e _ ht').1,↓reduceIte] using r⟩

theorem same (hs : s ∈ C) (ht : t ∈ C) :
    L.neg t = L.neg s ∧ L.pos t = L.pos s := by
  suffices hh : ∀ v, Relation.ReflTransGen (O.arc X Y E K) s v →
      v ∈ C ∧ L.neg v = L.neg s ∧ L.pos v = L.pos s from
    (hh t (P.bottom.2.2 s hs t ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,rfl,rfl⟩
  | @tail j k _ h ih =>
    have eq := P.along ih.1 h
    exact ⟨P.bottom.2.1 j ih.1 k h,eq.1.trans ih.2.1,eq.2.trans ih.2.2⟩

#print axioms same
end Pair
end UE.Game.Phase.Switch.Offers
