import UniformEquilibrium.TopValues
import UniformEquilibrium.IndexRobust

/-! If the local index at a fixed cutoff is nonzero at every state of a class,
then some state of the class has a uniform equilibrium payoff. -/
noncomputable section
namespace UE.Game.Top.Family
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}

variable (F : Family G m c C)

theorem solved (hf : G.Floor m) (hc : G.Cap m) (hn : C.Nonempty)
    (hg : ∀ s ∈ C, Continuous (F.g s))
    (hz : ∀ s ∈ C, Isolated (F.g s) (F.Z s))
    (hi : ∀ s ∈ C, ind (F.g s) (F.Z s) ≠ 0) :
    ∃ s ∈ C, G.Statewise s :=
  F.solve hf hc hn (robust C hg hz hi) (fun s hs => (hz s hs).2.1.isCompact)

#print axioms solved
end UE.Game.Top.Family
