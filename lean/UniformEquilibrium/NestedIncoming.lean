import UniformEquilibrium.NestedFamily
import UniformEquilibrium.TopGuardianCertificate

/-! Contact and witness data carried by an incoming zero-exit obstruction. -/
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

structure Incoming (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (L : Scheme I S) (scope : I → Finset S)
    (label : I → S → I → ℝ) (y : I → I → ℝ) : Prop where
  ok : L.Correct D.m η α C
  sub : ∀ i, C ⊆ scope i
  ext : ∀ i, Guardian.Exterior D η U (scope i) (label i)
  active : ∀ i, i ∉ L.book.members → scope i = C
  point : ∀ i t, t ∈ scope i → t ∉ C → y i ∈ U t
  owner : ∀ i, y i i = α i
  above : ∀ i, α ≤ y i
  ray : ∀ i, L.ray i = outside (scope i)
  high : ∀ i t, L.high i t = if t ∈ scope i then 0 else label i t i - α i
  low : ∀ i ∈ L.book.members, ∀ t, L.low i t = D.lo η t i - α i
  free : ∀ i, i ∉ L.book.members → L.low i = L.high i
  unresolved : ∀ i t, t ∈ scope i → t ∉ C → ¬ G.Statewise t

end UE.Game.Nested
