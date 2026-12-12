import UniformEquilibrium.TopIndex
import UniformEquilibrium.TopCoalition
import UniformEquilibrium.TopTilt

/-! The top-level implication at a fixed positive cutoff. Starting with
primitive score and tilt data, only the strict departure tests and
nonvanishing indices remain as inputs from the geometric construction. -/
noncomputable section
namespace UE.Game.Top.Tests
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {D : G.Data} {c : I → ℝ} {C B : Finset S}

variable (T : Tests G D.m c C)

theorem solved (hn : C.Nonempty) (hd : T.Departures)
    (hi : ∀ s ∈ C, ind (T.g s) (T.Z s) ≠ 0) : ∃ s ∈ C, G.Statewise s := by
  have hm := D.floors.converges D.caps
  have neg := T.negative hd
  obtain ⟨r,hr⟩ := hn
  have hb (i : I) : |c i| ≤ G.B := by rw [← T.common r hr]; exact D.bound r i
  obtain ⟨F,hg,hz⟩ := T.family hm neg hb
  exact F.solved D.floors D.caps ⟨r,hr⟩ (by rw [hg]; exact T.cg)
    (by rw [hg,hz]; exact T.isolated hm neg) (by rw [hg,hz]; exact hi)

theorem exclusion (hn : C.Nonempty) (ha : ∀ s ∈ C, ¬ G.Statewise s)
    (hd : T.Departures) : ∃ s ∈ C, ind (T.g s) (T.Z s) = 0 := by
  by_contra! hi
  obtain ⟨s,hs,h⟩ := T.solved hn hd hi
  exact ha s hs h

#print axioms solved
#print axioms exclusion
end UE.Game.Top.Tests
