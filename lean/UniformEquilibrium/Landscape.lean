import UniformEquilibrium.Common
import UniformEquilibrium.Morse

/-! A choice of the caps, boxes and a common generic perturbation. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A}

def Data.lo (D : G.Data) (η : ℝ) (s : S) (i : I) := D.m s i - η
def high (G : Game A) (_s : S) (_i : I) := G.B + 1

theorem Data.box_eq (D : G.Data) (η : ℝ) (s : S) :
    D.box η s = Set.Icc (D.lo η s) (G.high s) := by
  ext u
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem Data.nondegenerate (D : G.Data) {η : ℝ} (hη : 0 ≤ η) (s : S) (i : I) :
    D.lo η s i < G.high s i := by
  unfold lo high
  linarith only [hη, (abs_le.mp (D.bound s i)).2]

structure Landscape (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) : Prop where
  small : 0 < η ∧ η < 1
  potential : G.Potential D.m η c V
  generic : Morse.Generic V (D.lo η) G.high

theorem landscape (G : Game A) [Nonempty I] [∀ t i, Nonempty (A t i)] :
    ∃ (D : G.Data) (δ c : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ η, 0 < η → η ≤ δ → ∃ V, Landscape D η c V := by
  obtain ⟨D, δ, c, hd, ld, hc, h⟩ := G.foundation
  refine ⟨D, δ, c, hd, ld, hc, ?_⟩
  intro η hη lη
  obtain ⟨U, hU, ht⟩ := h η hη lη
  obtain ⟨p, hp, regular⟩ := Morse.exists_generic hU (D.lo η) G.high hc
  exact ⟨_, ⟨hη, lη.trans_lt ld⟩, ht p (fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm p i).trans hp.le), regular⟩

#print axioms landscape
end UE.Game
