import UniformEquilibrium.TopGuardianMerge

/-! A repeated offer in a binary switch cannot support the required
upper index at every vertex of a sink unless a guardian certificate
persists immediately above the event. -/
noncomputable section
namespace UE.Game.Guardian
open Filter Topology
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {G : Game A}

def Persists (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) :=
  ∃ (B : Finset S) (J : Menu A), B.Nonempty ∧ (∀ s ∈ B, n s ≤ (J s).card) ∧
    ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B J

end UE.Game.Guardian
end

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

theorem limits (hs : s ∈ C) : closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
  have eq : closure (U s) = U s := by
    rw [L.union_eq s (P.cr hs),closure_union,closure_closure,closure_closure]
  rw [eq]
  exact (F.event.upper s).2 (P.active s hs)

theorem lower_sets (hp : ∀ s ∈ C, Minima (L.pos s) α)
    (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    LowerSets D η V a U (fun i => min (α i) (β i)) C := by
  refine ⟨fun s hs => part_nonempty ((F.event.upper s).2 (P.active s hs)),
    fun _ hs => part_subset (P.limits hs),?_⟩
  intro i s hs e he
  rw [L.union_eq _ (P.cr hs)]
  rcases min_choice (α i) (β i) with h | h
  · obtain ⟨z,hz,hz',hz''⟩ := F.land.approx_label (L.poles _ (P.cr hs)).plus
      (hp s hs) (lt_add_of_pos_right (α i) he)
    exact ⟨z,.inl (subset_closure hz),by rw [h]; exact hz',hz''⟩
  obtain ⟨z,hz,hz',hz''⟩ := F.land.approx_label (L.poles _ (P.cr hs)).minus
    (hn s hs) (lt_add_of_pos_right (β i) he)
  exact ⟨z,.inr (subset_closure hz),by rw [h]; exact hz',hz''⟩

theorem persists (count : ∀ s ∈ C, n s ≤ ((O.both X Y E K s).card : ℝ)) :
    Guardian.Persists D η V a U n := by
  have rows (s : S) (hs : s ∈ C) : (O.both X Y E K s).Nonempty := by
    have hh := (F.event.pos s (P.active s hs)).trans_le (count s hs)
    exact card_pos.mp (by exact_mod_cast hh)
  obtain ⟨s,hs⟩ := P.bottom.1
  obtain ⟨α,hα⟩ := part_minima (L.poles s (P.cr hs)).plus
  obtain ⟨β,hβ⟩ := part_minima (L.poles s (P.cr hs)).minus
  have hp (t) (ht : t ∈ C) : Minima (L.pos t) α := (P.same hs ht).2.symm ▸ hα
  have hn (t) (ht : t ∈ C) : Minima (L.neg t) β := (P.same hs ht).1.symm ▸ hβ
  have arr := P.arrival rows hp hn
  obtain ⟨B,J,ne,sub,num,h⟩ := arr.continue_above F.land (P.lower_sets hp hn) (fun _ hs => P.limits hs)
  refine ⟨B,J,ne,?_,h⟩
  intro t ht
  rw [num t ht,P.count (sub ht)]
  exact count _ (sub ht)

end Pair

theorem Certified.pairing (h : O.Certified) (hn : ¬ Guardian.Persists D η V a U n) :
    O.Pairing := by
  intro X Y E K yr xy ey ky C sub bottom
  by_contra! hle
  have P : O.Pair X Y E K C := ⟨h,yr,xy,ey,ky,sub,bottom⟩
  exact hn (P.persists hle)

#print axioms Pair.persists
#print axioms Certified.pairing
end UE.Game.Phase.Switch.Offers
