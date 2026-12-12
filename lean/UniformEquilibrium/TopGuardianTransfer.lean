import UniformEquilibrium.TopGuardianArrival

/-! Transfer one strict test between two member sets that need not
be nested. They agree on the relevant incoming component. Terms lost
from the old sum are nonnegative, and terms gained cost arbitrarily little. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {i : I} {d : A s i}

theorem Strict.transfer (h : Strict D η W α B s M x)
    (land : Landscape D η c V) (tw : D.Tuple η V a W) (sub : W ≤ U)
    (active : ∀ t ∈ B, ¬ G.Statewise t) (active' : ∀ t ∈ C, ¬ G.Statewise t)
    (same : ∀ t ∈ B, W t = W s) (same' : ∀ t ∈ C, W t = W s)
    (hm : Minima (W s) α) (he : β i = α i) (hd : d ∉ M i) :
    ∃ v, Exterior D η U C v ∧ excess G C β v x i d < 0 := by
  obtain ⟨u,hu,low⟩ := h i d hd
  let r := -excess G B α u x i d / 2
  have hr : 0 < r := half_pos (neg_pos.mpr low)
  have ex (t : S) (ht : t ∈ B) :
      ∃ z ∈ W t, z i < α i + r ∧ z ∈ interior (D.box η t) :=
    land.approx_label ((tw t).2 (active t ht)) ((same t ht).symm ▸ hm)
      (lt_add_of_pos_right _ hr)
  choose! w hw hle hf using ex
  let v (t : S) := if t ∈ B then w t else u t
  refine ⟨v,?_,?_⟩
  · intro t h
    by_cases ht : t ∈ B
    · simp only [v,ht,↓reduceIte]
      exact ⟨fun h => (active _ ht h).elim,fun _ => ⟨sub t (hw t ht),hf t ht⟩⟩
    simp only [v,ht,↓reduceIte]
    exact hu.grow sub t ht
  have cmp : excess G C β v x i d ≤ excess G B α u x i d + r := by
    unfold excess
    rw [← Law.const (transition G (Function.update x i (Discounted.pure d))) r,← Law.add]
    refine Law.mono _ fun t => ?_
    by_cases ht : t ∈ B
    · by_cases ht' : t ∈ C
      · simp [ht,ht',hr.le]
      simp only [ht,ht',↓reduceIte,v,zero_add,he]
      linarith only [hle t ht]
    by_cases ht' : t ∈ C
    · have mem := ((hu t ht).2 (active' t ht')).1
      rw [same' _ ht'] at mem
      simp only [ht,ht',↓reduceIte]
      linarith only [hm.lower _ (subset_closure mem) i,hr]
    simp [v,ht,ht',he,hr.le]
  exact cmp.trans_lt (by unfold r; linarith only [low])

#print axioms Strict.transfer
end UE.Game.Guardian
