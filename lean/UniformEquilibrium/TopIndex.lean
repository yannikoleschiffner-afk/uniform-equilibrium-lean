import UniformEquilibrium.TopValues
import UniformEquilibrium.IndexRobust

/-! A nonzero local index at the fixed cutoff yields an implemented
payoff in every bottom component. -/
noncomputable section
namespace UE.Game.Top.Family
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}

variable (F : Family G m c C)

theorem bottom_occupation (hf : G.Floor m) (hc : G.Cap m)
    (hg : ∀ s ∈ C, Continuous (F.g s))
    (hz : ∀ s ∈ C, Isolated (F.g s) (F.Z s))
    (hi : ∀ s ∈ C, ind (F.g s) (F.Z s) ≠ 0)
    (hB : Bottom F.edge C B) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b B Unit) := by
  obtain ⟨R⟩ := F.rows hB (robust C hg hz hi) (fun s hs => (hz s hs).2.1.isCompact)
  exact R.occupation (hf.converges hc) hB.1

theorem bottom_implementation (hf : G.Floor m) (hc : G.Cap m)
    (hg : ∀ s ∈ C, Continuous (F.g s))
    (hz : ∀ s ∈ C, Isolated (F.g s) (F.Z s))
    (hi : ∀ s ∈ C, ind (F.g s) (F.Z s) ≠ 0)
    (hB : Bottom F.edge C B) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s ∈ B, (∀ n ≥ N, G.Pass s σ b ε (fun u => avg u n)) ∧
        ∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s σ b ε (fun u => disc u q) := by
  obtain ⟨b,hb,⟨O⟩⟩ := F.bottom_occupation hf hc hg hz hi hB
  exact ⟨b,hb,O.implementation hc⟩

theorem solved (hf : G.Floor m) (hc : G.Cap m) (hn : C.Nonempty)
    (hg : ∀ s ∈ C, Continuous (F.g s))
    (hz : ∀ s ∈ C, Isolated (F.g s) (F.Z s))
    (hi : ∀ s ∈ C, ind (F.g s) (F.Z s) ≠ 0) :
    ∃ s ∈ C, G.Statewise s :=
  F.solve hf hc hn (robust C hg hz hi) (fun s hs => (hz s hs).2.1.isCompact)

#print axioms bottom_occupation
#print axioms bottom_implementation
#print axioms solved
end UE.Game.Top.Family
