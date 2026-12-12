import UniformEquilibrium.AllocationLevels
import UniformEquilibrium.BranchShared
import UniformEquilibrium.MorseFloors

/-! A regular interval is closed at the lower end for the height
exclusion. The upper endpoint may be a critical height. All tuples,
including that final tuple, are taken in the strict sublevels. -/
noncomputable section
namespace UE.Game
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {x α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}

structure Regular (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a b : ℝ)
    (U W : S → Set (I → ℝ)) : Prop where
  land : Landscape D η c V
  pos : 0 < a
  lt : a < b
  gap : ∀ t ∈ Ico a b, t ∉ heights V (D.lo η) G.high
  lower : D.Tuple η V a U
  upper : D.Tuple η V b W
  sub : U ≤ W

namespace Regular
variable (R : Regular D η c V a b U W)

def levels (r : ℝ) (s : S) : Set (I → ℝ) :=
  if G.Statewise s then {D.v s} else
    connectedComponentIn (below (V s) (D.lo η s) (G.high s) r) (R.lower.pick s)

include R

theorem mem (hs : ¬ G.Statewise s) (h : a ≤ r) :
    R.lower.pick s ∈ below (V s) (D.lo η s) (G.high s) r :=
  below_mono h (part_subset ((R.lower s).2 hs) (R.lower.pick_mem s))

theorem tuple (h : a ≤ r) : D.Tuple η V r (R.levels r) := by
  intro s
  refine ⟨fun hs => by simp [levels,hs],fun hs => ?_⟩
  simpa only [levels,hs,↓reduceIte] using
    (show connectedComponentIn _ (R.lower.pick s) ∈ parts _ from ⟨_,R.mem hs h,rfl⟩)

theorem pick_mem (s : S) (h : a ≤ r) : R.lower.pick s ∈ R.levels r s := by
  by_cases hs : G.Statewise s
  · rw [(R.tuple h s).1 hs,← (R.lower s).1 hs]
    exact R.lower.pick_mem s
  simpa only [levels,hs,↓reduceIte] using mem_connectedComponentIn (R.mem hs h)

theorem left : R.levels a = U := by
  funext s
  by_cases hs : G.Statewise s
  · exact ((R.tuple le_rfl s).1 hs).trans ((R.lower s).1 hs).symm
  exact part_eq_of_meet ((R.tuple le_rfl s).2 hs) ((R.lower s).2 hs)
    (R.pick_mem s le_rfl) (R.lower.pick_mem s)

theorem right : R.levels b = W := by
  funext s
  by_cases hs : G.Statewise s
  · exact ((R.tuple R.lt.le s).1 hs).trans ((R.upper s).1 hs).symm
  exact part_eq_of_meet ((R.tuple R.lt.le s).2 hs) ((R.upper s).2 hs)
    (R.pick_mem s R.lt.le) (R.sub s (R.lower.pick_mem s))

theorem mono (_hr : a ≤ r) (hrq : r ≤ q) : R.levels r ≤ R.levels q := by
  intro s
  unfold levels
  split
  · exact le_rfl
  exact connectedComponentIn_mono _ (below_mono hrq)

theorem segment (hr : a ≤ r) (hq : q ≤ b) (h : r < q) :
    Regular D η c V r q (R.levels r) (R.levels q) :=
  ⟨R.land,R.pos.trans_le hr,h,fun _ hu => R.gap _ ⟨hr.trans hu.1,hu.2.trans_le hq⟩,
    R.tuple hr,R.tuple (hr.trans h.le),R.mono hr h.le⟩

theorem indices [∀ s i, Nonempty (A s i)] (hs : ¬ G.Statewise s) :
    R.lower.N s = R.upper.N s := by
  obtain ⟨Y,hY,hsub,heq⟩ := R.upper.regular R.land R.pos R.lt R.gap
  have he : Y = U := by
    funext t
    by_cases ht : G.Statewise t
    · exact ((hY t).1 ht).trans ((R.lower t).1 ht).symm
    exact (R.land.generic.regular_continuation R.land.potential.smooth R.lt R.gap
      ((R.upper t).2 ht)).unique ⟨(hY t).2 ht,hsub t⟩ ⟨(R.lower t).2 ht,R.sub t⟩
  subst Y
  exact (heq s hs).symm

theorem closure_part (hr : r ∈ Ico a b) (hs : ¬ G.Statewise s) :
    closure (R.levels r s) ∈ parts (through (V s) (D.lo η s) (G.high s) r) := by
  have hx := (R.tuple hr.1 s).2 hs
  have hh : below (V s) (D.lo η s) (G.high s) r ⊆ through (V s) (D.lo η s) (G.high s) r :=
    fun z hz => ⟨hz.1,(show V s z < r from hz.2).le⟩
  obtain ⟨L,⟨hl,hs'⟩,_⟩ := part_above hh hx
  obtain ⟨x,hx'⟩ := part_nonempty hx
  have he := R.land.generic.whole_closure R.land.potential.smooth hx hl
    (subset_closure hx') (hs' hx') (fun _ _ hp => R.gap r hr (peak_height hp))
  exact he ▸ hl

#print axioms indices
#print axioms closure_part
end Regular
end UE.Game
