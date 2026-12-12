import UniformEquilibrium.IndexScore

/-! Interface between the index calculation and the top-level occupation. -/
namespace UE.Game.Top
open Topology UE.Discounted UE.Index
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

def Robust (C : Finset S) (g : ∀ s, Score A s) (Z : ∀ s, Set (Mix A s)) : Prop :=
  ∀ U : ∀ s, Set (Mix A s), (∀ s ∈ C, ∀ x ∈ Z s, U s ∈ 𝓝 x) →
    ∃ η : ℝ, 0 < η ∧ ∀ Δ : (∀ s, Mix A s) → ∀ s i, A s i → ℝ,
      (∀ s i d, Continuous (fun X => Δ X s i d)) →
      (∀ X s i d, |Δ X s i d| ≤ η) →
      ∃ X : ∀ s, Mix A s, ∀ s ∈ C, X s ∈ U s ∧
        ∀ i, Best (X s i) (fun d => g s (X s) i d + Δ X s i d)

end UE.Game.Top
