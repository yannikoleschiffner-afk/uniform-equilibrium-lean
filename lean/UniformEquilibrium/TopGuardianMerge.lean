import UniformEquilibrium.TopGuardianGlue
import UniformEquilibrium.TopGuardianPersistence

/-! The intersections in a sink form a guardian network at the closed
upper tuple. An action omitted inside a top rectangle exits the sink by
the transferred test. A change outside the top rectangle exits the entire
switching block by the saddle classification. -/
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

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem exits (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (Q : Piece D η U C s M (O.row X Y E K s M) α)
    (hz : ∀ i, z i ∈ O.row X Y E K s M i)
    (i : I) (d : A s i) (hd : d ∉ O.row X Y E K s M i) :
    ∃ t ∉ C, 0 < (G.move s (Function.update z i d)).mass t := by
  have T := P.top hs hM
  have inM (j) := Q.sub j (hz j)
  by_cases hin : d ∈ M i
  · have sz : 1 < (M i).card := one_lt_card.mpr
      ⟨d,hin,z i,inM i,fun e => hd (e.symm ▸ hz i)⟩
    have hy := own_corner inM hin
    obtain ⟨x,hx⟩ := Q.prepared
    obtain ⟨u,_,low⟩ := Q.tests x hx i d hd
    refine ⟨_,?_,zero_lt_one.trans_eq (T.deterministic hy).2.symm⟩
    intro ht
    let v (t : S) (_ : I) := if t ∈ C then 0 else u t i - α i
    have eq : excess G C α u x i d = v (G.destination ⟨s,Function.update z i d⟩) i := by
      rw [excess,transition_mean]
      have h := T.corner_score (P.inclusion hs hM hx.1) sz hy v
      rw [Function.update_self] at h
      exact h
    rw [eq] at low
    simp [v,ht] at low
  let y : Mix A s := fun j => Discounted.pure (z j)
  have no : ¬ G.Stays H (Function.update y i (Discounted.pure d)) :=
    fun h => hin ((T.safe y (pure_mem inM) i d).mpr h)
  unfold Stays at no
  push Not at no
  obtain ⟨t,hp,ht⟩ := no
  have eq : (transition G (Function.update y i (Discounted.pure d))).mass t =
      (G.move s (Function.update z i d)).mass t := by
    refine (Law.congr_support _ (g := fun _ => (G.move s (Function.update z i d)).mass t)
      ?_).trans (Law.const _ _)
    intro a ha
    have he : a = Function.update z i d := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact (play_pos ha).1
      rw [Function.update_of_ne hj]
      have h := (play_pos ha).2 j hj
      by_contra hn
      simp [y,Discounted.pure,hn] at h
    rw [he]
  exact ⟨t,fun h => ht (L.block.sub (P.cr h)),hp.trans_eq eq⟩

theorem network (rows : ∀ s ∈ C, (O.both X Y E K s).Nonempty)
    (hp : ∀ s ∈ C, Minima (L.pos s) α) (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    Guardian.Network G C (O.menu X Y E K) := by
  refine ⟨P.bottom.1,P.active,fun s hs => (rows s hs).image _,fun _ hs => P.separate hs,
    ?_,?_,?_,fun _ hs _ ht => P.connect hs ht⟩
  · intro s hs N hN i j hi hj
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    have sub := (P.projection hs hM).2.1
    exact (P.top hs hM).unique i j (hi.trans_le (card_le_card (sub _)))
      (hj.trans_le (card_le_card (sub _)))
  · intro s hs N hN y hy
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    exact ⟨_,P.chosen hs hM hy⟩
  intro s hs N hN y hy i d hd
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact P.exits hs hM (P.glued hs hM (hp _ hs) (hn _ hs)) hy i d hd

theorem common (hs : s ∈ C) (ht : t ∈ C) : U s = U t := by
  rw [L.union_eq s (P.cr hs),L.union_eq t (P.cr ht),(P.same hs ht).1,(P.same hs ht).2]

theorem arrival (rows : ∀ s ∈ C, (O.both X Y E K s).Nonempty)
    (hp : ∀ s ∈ C, Minima (L.pos s) α) (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    Arrival D η U (fun i => min (α i) (β i)) C (O.menu X Y E K) := by
  refine ⟨P.network rows hp hn,fun _ hs _ ht => P.common hs ht,?_,?_,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact (part_subset ((F.event.upper s).2 (P.active s hs))).trans Set.inter_subset_left
  · intro s hs
    rw [L.union_eq s (P.cr hs)]
    exact (hp _ hs).closure_eq.union (hn _ hs).closure_eq
  · intro s hs N hN
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    exact (P.glued hs hM (hp _ hs) (hn _ hs)).prepared
  intro s hs N hN
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact (P.glued hs hM (hp _ hs) (hn _ hs)).tests

#print axioms arrival
end Pair
end UE.Game.Phase.Switch.Offers
