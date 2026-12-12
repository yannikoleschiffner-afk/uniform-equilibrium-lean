import UniformEquilibrium.NestedFrame
import UniformEquilibrium.BranchMotion

/-! Move the contact hazards and then the exterior labels. The
parameter space includes the boundary labels as well as a point in
the box interior of each removed state. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}

namespace File.Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)

include h in
theorem in_closure (i : I) (t : S) (ht : t ∈ H) : P.pt i ∈ closure (U t) := by
  by_cases hi : i ∈ P.plan.book.members
  · exact subset_closure (h.frozen i hi t (h.sub i ht))
  exact h.point i hi t ht

include h red land tu in
theorem move_labels :
    ∃ d : I → S → I → ℝ, (∀ i, D.Inputs η (d i)) ∧
      (∀ i, i ∉ R.book.members → Guardian.Exterior D η U C (d i)) ∧
      ∀ s ∈ C, (R.rebase (increments C α d) (outside C)).Carries G C s (v s) := by
  let J := I × {t // t ∈ H}
  let w (j : J) := P.pt j.1
  let F (j : J) := V j.2.val
  let X (j : J) := U j.2.val
  let l (j : J) := D.lo η j.2.val
  let u (j : J) := G.high j.2.val
  obtain ⟨Q,z,hQ,hw,hz,hint,hmem⟩ := move_exterior
    (J := J) (F := F) (l := l) (u := u) (w := w) (U := X) (b := b)
    (fun j => (land.potential.smooth _).continuous)
    (fun j => D.nondegenerate land.small.1.le j.2.val)
    (fun j => (tu _).2 (h.live _ j.2.property))
    (fun j => h.in_closure _ _ j.2.property)
  let Y := ↥Q
  let _ : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp hQ
  let f (y : Y) (i : I) (t : S) :=
    if ht : t ∈ H then y.val (i,⟨t,ht⟩) else P.label i t
  let e (y : Y) := increments C α (f y)
  have he (i : I) (t : S) : Continuous (fun y => e y i t) := by
    by_cases ht : t ∈ C
    · simp only [e,increments,excess,ht,↓reduceIte]
      exact continuous_const
    simp only [e,increments,excess,ht,↓reduceIte]
    by_cases hm : t ∈ H
    · simp only [f,hm,↓reduceDIte]
      have hc : Continuous (fun y : Y => y.val (i,⟨t,hm⟩)) :=
        (continuous_apply ((i,⟨t,hm⟩) : J)).comp
          (show Continuous (fun y : Y => (y.val : J → I → ℝ)) from continuous_subtypeVal)
      exact ((continuous_apply i).comp hc).sub continuous_const
    simp only [f,hm,↓reduceDIte]
    exact continuous_const
  have ok (y : Y) (i : I) : D.Inputs η (f y i) := by
    intro t
    by_cases ht : t ∈ H
    · refine ⟨fun hs => (h.live _ ht hs).elim,fun _ => ?_⟩
      rw [Data.box_eq]
      simpa only [f,ht,↓reduceDIte] using (hmem _ y.property (i,⟨t,ht⟩)).1
    simpa only [f,ht,↓reduceDIte] using h.inputs i t
  have outside' (y : Y) (i : I) (hi : i ∉ R.book.members) (t : S) (ht : t ∉ H) :
      G.live V t (f y i t) ≤ b-g := by
    simpa only [f,ht,↓reduceDIte] using h.gaps i (fun hv => hi (red.extend hv)) t ht
  have move (y : Y) : R.Motion G D.m η α H C g (e y) (outside C) := by
    refine h.motion red (ok y) ?_ (outside' y)
    intro i hi t _
    by_cases ht : t ∈ H
    · simp only [UE.Game.live,h.live t ht,↓reduceIte,f,ht,↓reduceDIte]
      exact (hmem _ y.property (i,⟨t,ht⟩)).2.1
    exact (outside' y i hi t ht).trans (sub_le_self _ h.ready.gap.le)
  let p : Y := ⟨w,hw⟩
  let q : Y := ⟨z,hz⟩
  refine ⟨f q,ok q,?_,?_⟩
  · intro i hi t ht
    by_cases hm : t ∈ H
    · obtain ⟨hz',hint'⟩ := hint (i,⟨t,hm⟩)
      simp only [f,hm,↓reduceDIte]
      exact ⟨fun hs => (h.live t hm hs).elim,fun _ =>
        ⟨hz',Data.mem_interior_box.mpr hint'⟩⟩
    have old := h.ext i t (by rwa [h.current' red i hi])
    simpa only [f,hm,↓reduceDIte] using old
  intro s hs
  have init : f p = fun i t => if t ∈ H then P.pt i else P.label i t := by
    funext i t
    by_cases ht : t ∈ H <;> simp [f,p,w,ht]
  have sub : H ⊆ R.book.root := by rw [red.root]; exact h.root
  refine red.toLink.move (v := e) (a' := fun _ => outside C) sub he
    (fun _ => continuous_const) move hs p q ?_
  unfold e
  rw [init,h.original red]
  exact red.toLink.change_hazard sub red.idle (h.ray' red) hs (red.carries s hs)

#print axioms move_labels
end File.Frame
end UE.Game.Nested
