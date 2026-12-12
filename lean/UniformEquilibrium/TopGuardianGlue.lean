import UniformEquilibrium.TopGuardianPieces
import UniformEquilibrium.AllocationOrdered

/-! On the low restriction, take the smaller coordinate minimum for
each owner. A varying owner is free on the high side, hence every
allowed product on the low side also passes the high-side tests. -/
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

omit [∀ s i, Nonempty (A s i)] in
theorem Piece.glue {T : ∀ i, Finset (A s i)}
    (lo : Piece D η U C s M N β) (hi : Piece D η U C s M T α)
    (sub : ∀ i, N i ⊆ T i)
    (order : ∀ i, 1 < (M i).card → D.lo η s i < α i ∧ β i ≤ α i) :
    Piece D η U C s M N (fun i => min (α i) (β i)) := by
  let δ := fun i => min (α i) (β i)
  have he (k : I) (hk : 1 < (N k).card) : δ k = β k :=
    min_eq_right (order k (hk.trans_le (card_le_card (lo.sub k)))).2
  have eq (x : Mix A s) : Allowed G D.m (ceiling δ η) s N x ↔
      Allowed G D.m (ceiling β η) s N x := by
    constructor
    · intro h
      refine ⟨h.1,fun k hk ht i hne d => ?_⟩
      have hh := h.2 k hk (by rw [ceiling,he k hk]; exact ht) i hne d
      unfold reference ceiling at hh
      rw [he k hk] at hh
      exact hh
    intro h
    refine ⟨h.1,fun k hk ht i hne d => ?_⟩
    unfold reference ceiling at ht ⊢
    rw [he _ hk] at ht ⊢
    exact h.2 _ hk ht _ hne _
  obtain ⟨x,hx⟩ := lo.prepared
  refine ⟨lo.sub,⟨x,(eq x).mpr hx⟩,?_⟩
  intro y hy i d hd
  by_cases hab : β i ≤ α i
  · obtain ⟨u,hu,low⟩ := lo.tests y ((eq y).mp hy) i d hd
    exact ⟨u,hu,by simpa only [excess,min_eq_right hab] using low⟩
  have hhi : Allowed G D.m (ceiling α η) s T y := by
    refine ⟨fun i d h => sub i (hy.1 i d h),?_⟩
    intro k hv ht
    exact ((order _ (hv.trans_le (card_le_card (hi.sub k)))).1.ne
      (floor_iff.mp ht).symm).elim
  have hd' : d ∉ T i := by
    intro h
    obtain ⟨a,ha⟩ := (y i).some_mass
    have mem := hy.1 i a ha
    exact hab (order i (one_lt_card.mpr
      ⟨d,hi.sub i h,a,lo.sub i mem,fun e => hd (e.symm ▸ mem)⟩)).2
  obtain ⟨u,hu,low⟩ := hi.tests y hhi i d hd'
  exact ⟨u,hu,by simpa only [excess,min_eq_left (le_of_not_ge hab)] using low⟩

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem glued (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hp : Minima (L.pos s) α) (hn : Minima (L.neg s) β) :
    Piece D η U C s M (O.row X Y E K s M) (fun i => min (α i) (β i)) := by
  obtain ⟨M₀,M₁,l,r,sl,sr,eq⟩ := P.pieces hs hM hp hn
  obtain ⟨_,sub,z,hz⟩ := P.projection hs hM
  have same := P.same hs (P.chosen hs hM hz).1
  have order (k : I) (hk : 1 < (M k).card) :=
    L.ordered (P.cr hs) (P.member hs hM) hk (fun i => sub i (hz i)) same.2 same.1 hp hn
  split at eq
  next h =>
    rw [eq] at sr ⊢
    refine l.glue r sr ?_
    intro k hk
    have ht := (L.better (P.cr hs) (P.member hs hM) hk).mp h
    obtain ⟨he,hl⟩ := (order k hk).2.1 ht
    rw [he]
    exact ⟨(order k hk).1,hl.le⟩
  next h =>
    rw [eq] at sl ⊢
    rw [show (fun i => min (α i) (β i)) = (fun i => min (β i) (α i)) from
      funext fun _ => min_comm _ _]
    refine r.glue l sl ?_
    intro k hk
    have ht : L.e k < 0 :=
      lt_of_le_of_ne (le_of_not_gt (mt (L.better (P.cr hs) (P.member hs hM) hk).mpr h))
        ((P.top hs hM).varies k hk)
    obtain ⟨he,hl⟩ := (order k hk).2.2 ht
    rw [he]
    exact ⟨(order k hk).1,hl.le⟩

#print axioms glued
end Pair
end UE.Game.Phase.Switch.Offers
