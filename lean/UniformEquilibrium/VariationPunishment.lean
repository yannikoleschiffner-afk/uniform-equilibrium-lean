import UniformEquilibrium.Variation
import UniformEquilibrium.DiscountedEvaluations

/-! The two uniform minmax guarantees and the recursion, without a
regularity assumption on the discounted values. -/
namespace UE.Discounted
open Filter Topology
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable (G : Game A)

theorem punishment :
    ∃ m : S → I → ℝ, G.Cap m ∧ G.Floor m ∧
      (∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))) ∧
      (∀ s i, |m s i| ≤ G.B) ∧
      (∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)) :=
  punishment_of_bv G (value_boundedVariation G)

/-- The same values work for both the average and the discounted payoff. -/
theorem punishment_both :
    ∃ m : S → I → ℝ, (∀ i, Both G i (fun s => m s i)) ∧
      (∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))) ∧
      (∀ s i, |m s i| ≤ G.B) ∧
      (∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)) := by
  obtain ⟨m, _, _, h, hb, hr⟩ := punishment G
  exact ⟨m, fun i => (slow_of_bv G i (value_boundedVariation G i) (h i)).both, h, hb, hr⟩

#print axioms punishment
#print axioms punishment_both
end UE.Discounted
