import UniformEquilibrium.TopGuardianPairs

/-! Project a nonempty intersection of retained action sets back to
a rectangle. Separation at the top ensures no multiplicity is lost. -/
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

theorem project_eq (h : O.retained X Y E K s M = (G.switchRow s L.e N).acts)
    (hn : ∃ z : Joint A s, ∀ i, z i ∈ N i) : O.row X Y E K s M = N := by
  obtain ⟨z,hz⟩ := hn
  funext i
  ext d
  constructor
  · intro hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    have mem := (mem_filter.mp hy).2
    rw [h] at mem
    obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp mem
    have eq : v = y := eq_of_heq (Sigma.mk.inj he).2
    subst v
    exact hv _
  intro hd
  refine mem_image.mpr ⟨Function.update z i d,mem_filter.mpr ⟨mem_univ _,?_⟩,
    Function.update_self _ _ _⟩
  rw [h]
  exact (G.switch_acts _ _ _).mpr ⟨_,own_corner hz hd,rfl⟩

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem projection (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    O.retained X Y E K s M = (G.switchRow s L.e (O.row X Y E K s M)).acts ∧
    (∀ i, O.row X Y E K s M i ⊆ M i) ∧
    ∃ z : Joint A s, ∀ i, z i ∈ O.row X Y E K s M i := by
  have eq := (P.low hs hM).2
  have aux {B N} (h : L.Restricted s M B N)
      (e : O.retained X Y E K s M = (G.switchRow s L.e N).acts) :
      O.retained X Y E K s M = (G.switchRow s L.e N).acts ∧ (∀ i, N i ⊆ M i) ∧
        ∃ z : Joint A s, ∀ i, z i ∈ N i := by
    obtain ⟨p,hp⟩ := (P.low hs hM).1
    rw [e] at hp
    obtain ⟨z,hz,_⟩ := (G.switch_acts _ _ _).mp hp
    exact And.intro e (And.intro h.sub (show ∃ z : Joint A s, ∀ i, z i ∈ N i from ⟨z,hz⟩))
  split at eq
  · obtain ⟨_,_,_,_,_,_,_,r,e,_⟩ := P.left hs hM
    have h := aux r (eq.trans e)
    rwa [project_eq h.1 h.2.2]
  obtain ⟨_,_,_,_,_,_,_,r,e,_⟩ := P.right hs hM
  have h := aux r (eq.trans e)
  rwa [project_eq h.1 h.2.2]

theorem inclusion (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    rectangle (O.row X Y E K s M) ⊆ rectangle M :=
  fun _ hx i d hd => (P.projection hs hM).2.1 i (hx i d hd)

theorem count (hs : s ∈ C) : (O.menu X Y E K s).card = (O.both X Y E K s).card := by
  refine card_image_of_injOn ?_
  intro M hM N hN he
  obtain ⟨z,hz⟩ := (P.projection hs hM).2.2
  have h := pure_mem hz
  have h' := h
  rw [he] at h'
  by_contra hn
  have dis := (L.fam _ (P.cr hs)).2.1 _ (P.member hs hM) _ (P.member hs hN) hn
  exact Set.disjoint_left.mp dis (P.inclusion hs hM h) (P.inclusion hs hN h')

theorem separate (hs : s ∈ C) : Separate (O.menu X Y E K) s := by
  intro M hM N hN hn
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hN
  have dis := (L.fam _ (P.cr hs)).2.1 _ (P.member hs hT) _ (P.member hs hZ)
    (fun eq => hn (eq ▸ rfl))
  exact dis.mono (P.inclusion hs hT) (P.inclusion hs hZ)

theorem chosen (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hz : ∀ i, z i ∈ O.row X Y E K s M i) :
    G.destination ⟨s,z⟩ ∈ C ∧ (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
  have h := P.projection hs hM
  refine ⟨P.bottom.2.1 _ hs _ ⟨M,hM,⟨s,z⟩,?_,rfl⟩,
    ((P.top hs hM).deterministic (fun i => h.2.1 i (hz i))).2⟩
  change Sigma.mk s z ∈ O.retained X Y E K s M
  rw [h.1]
  exact (G.switch_acts _ _ _).mpr ⟨_,hz,rfl⟩

theorem connect (hs : s ∈ C) (ht : t ∈ C) :
    Relation.ReflTransGen (Arc G (O.menu X Y E K)) s t := by
  suffices hh : ∀ v, Relation.ReflTransGen (O.arc X Y E K) s v →
      v ∈ C ∧ Relation.ReflTransGen (Arc G (O.menu X Y E K)) s v from
    (hh t (P.bottom.2.2 _ hs _ ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,.refl⟩
  | @tail j k _ h ih =>
    refine ⟨P.bottom.2.1 _ ih.1 _ h,ih.2.tail ?_⟩
    obtain ⟨M,hM,p,hp,rfl⟩ := h
    change p ∈ O.retained X Y E K j M at hp
    rw [(P.projection ih.1 hM).1] at hp
    obtain ⟨z,hz,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact ⟨_,mem_image_of_mem _ hM,z,hz,zero_lt_one.trans_eq (P.chosen ih.1 hM hz).2.symm⟩

#print axioms count
#print axioms connect
end Pair
end UE.Game.Phase.Switch.Offers
