import UniformEquilibrium.NestedIncoming
import UniformEquilibrium.AllocationBridge
import UniformEquilibrium.BranchGraph

/-! Interface for the nested family. The contact data are needed only
for obstructions that have reached the pending set of a completed tuple. -/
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

open Morse
variable [∀ s i, Nonempty (A s i)]

def HasIncoming (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (Y : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ h : D.Tuple η V a Y, ∃ α L scope label y,
    Incoming D η Y α C L scope label y ∧
    (∀ s ∈ C, Minima (Y s) α) ∧ G.WeakComm D.m α η C ∧
    ∀ s ∈ C, L.Passes G C s ∧ L.Carries G C s (h.N s)

structure Sources (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (Reg Arr : Obstacle I S) : Prop where
  land : G.Landscape D η c V
  top : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
    ∀ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → W s = D.box η s) →
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K
  asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg a U K →
    ∃ B, D.Boundary η V Reg Arr b W B
  birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
      F.Birth R → E.Protected (Arr a) H W → False
  start : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
      (∀ s ∉ H, U s = closure (W s)) → E.Protected (Arr a) H W
  nonempty : ∀ {a Y C}, Arr a Y C → C.Nonempty
  common : ∀ {a Y C}, Arr a Y C → ∀ s ∈ C, ∀ t ∈ C, Y s = Y t
  arrival : ∀ {a U n w H u W} (_F : Phase D η c V a U n w H u W)
    {Y C} (h : Completion D η V a U H W Y), (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) →
      C ⊆ H → Arr a Y C → HasIncoming D η V a Y C

end UE.Game.Nested
