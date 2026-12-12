import UniformEquilibrium.AllocationObstruction
import UniformEquilibrium.TopGuardianCertificate
import UniformEquilibrium.BranchExcludes

/-! A restricted row and the witness retained with it at a switch. -/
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

structure Restricted (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S)
    (D' : ∀ i, Finset (A s i)) : Prop where
  sub : ∀ i, D' i ⊆ M i
  corners : ∀ y : Joint A s, (∀ i, y i ∈ D' i) ↔
    (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C

def Lower (L : F.Switch R) (s : S) (X K : Finset S) (M : ∀ i, Finset (A s i))
    (A' : Finset (Σ t, Joint A t)) : Prop :=
  ∃ C ⊆ K, s ∈ C ∧ ∃ Y D' α,
    Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y ∧
    L.Restricted s M C D' ∧ A' = (G.switchRow s L.e D').acts ∧
    (∀ t ∈ C, Y t = Y s) ∧ Morse.Minima (Y s) α ∧
    (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
      ∀ x, Allowed G D.m (ceiling α η) s D' x → Strict D η Y α C s D' x

end Phase.Switch
end UE.Game
