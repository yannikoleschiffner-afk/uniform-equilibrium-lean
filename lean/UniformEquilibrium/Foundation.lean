import UniformEquilibrium.Potential
import UniformEquilibrium.VariationPunishment

/-!
For an arbitrary game we obtain caps, one-stage recursion, public
continuations on solved states and a family of smooth potentials. No
selection or regularity hypotheses on the game are required.
-/
noncomputable section
namespace UE.Game
open Discounted Finset Filter Topology
open scoped ContDiff Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

/-- A fixed choice of punishment values and solutions where they exist. -/
structure Data where
  m : S → I → ℝ
  v : S → I → ℝ
  caps : G.Cap m
  floors : G.Floor m
  recur : ∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)
  bound : ∀ s i, |m s i| ≤ G.B
  vbound : ∀ s i, |v s i| ≤ G.B
  solved : ∀ s, G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s (v s) e

variable [∀ t i, Nonempty (A t i)]
theorem exists_data : Nonempty G.Data := by
  obtain ⟨m, cm, fm, _, bm, rm⟩ := punishment G
  have aux (s : S) : ∃ v, (∀ i, |v i| ≤ G.B) ∧
      (G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s v e) := by
    by_cases h : G.Statewise s
    · obtain ⟨v, bv, hv⟩ := G.fixed_target h
      exact ⟨v, bv, fun _ => hv⟩
    exact ⟨m s, bm s, fun hs => (h hs).elim⟩
  choose v bv ok using aux
  exact ⟨⟨m, v, cm, fm, rm, bm, bv, ok⟩⟩

theorem foundation [Nonempty I] :
    ∃ (D : G.Data) (δ c : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ η, 0 < η → η ≤ δ → ∃ U : S → (I → ℝ) → ℝ,
        (∀ t, ContDiff ℝ ∞ (U t)) ∧ ∀ p : I → ℝ, (∀ i, |p i| ≤ c) →
          G.Potential D.m η c (fun t u => U t u + tilt p u) := by
  obtain ⟨D⟩ := G.exists_data
  exact ⟨D, G.potentials D.caps⟩

#print axioms foundation
end UE.Game
