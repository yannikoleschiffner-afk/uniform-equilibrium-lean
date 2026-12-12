import UniformEquilibrium.NestedRebuild
import UniformEquilibrium.BranchCuts

/-! Two uses of the same reconstruction. A regular level does not
change the frozen set. At a critical level, points frozen there
belong to the selected closed component. -/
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

namespace File

theorem State.number (h : P.State D η U α H v g) {n : S → ℝ}
    (eq : ∀ t ∈ H, v t = n t) : P.State D η U α H n g :=
  { h with carry := fun t ht => by rw [← eq _ ht]; exact h.carry t ht }

theorem Present.number (h : P.Present D η V b U α H v g) {n : S → ℝ}
    (eq : ∀ t ∈ H, v t = n t) : P.Present D η V b U α H n g :=
  { h with carry := fun t ht => by rw [← eq _ ht]; exact h.carry t ht }

theorem State.floors (h : P.State D η U α H v g) (full : P.plan.Covered D.m η α H) :
    Regular.Floors D η H α := by
  intro s hs i he t ht
  by_cases hi : i ∈ P.plan.book.members
  · exact h.tight i hi t ht
  unfold Data.lo at he
  linarith only [he,full i hi s hs]

namespace Frame
variable (h : P.Frame D η c V b U α H v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)
include h land tu

theorem neutral (hb : 0 < b) (full : P.plan.Covered D.m η α H) :
    ∃ B ⊆ H, G.StrongComm D.m α η B ∧ ∃ Q : File I S, ∃ a,
      Q.Present D η V b U α B v a ∧ Q.plan.Covered D.m η α B := by
  obtain ⟨B,hB,red,hc,comm⟩ :=
    (h.ready.reduction h.ne h.low h.free h.carry).bottom land.small.1 full
  obtain ⟨Q,a,st,cont,cov,_⟩ := h.recover red land tu hb le_rfl h.frozen hc
  exact ⟨B,hB,comm,Q,a,⟨st,cont,fun t ht => h.live t (hB ht),fun t ht => h.minima t (hB ht),
    fun s hs t ht => h.common s (hB hs) t (hB ht),comm.weak⟩,cov⟩

theorem normalize (hb : 0 < b) (hu : U ≤ Y) (eq : ∀ t ∈ H, Y t = closure (U t)) :
    ∃ B ⊆ H, G.StrongComm D.m α η B ∧ ∃ Q : File I S, ∃ a,
      Q.Present D η V b Y α B v a ∧ Q.plan.Covered D.m η α B ∧ Q.Gaps G V b B a := by
  obtain ⟨K,R,red,full⟩ :=
    (h.ready.reduction h.ne h.low h.free h.carry).complete h.toState.bound
  obtain ⟨B,_,final,hc,comm⟩ := red.bottom land.small.1 full
  have pts (i : I) (_ : i ∈ R.book.members) (t : S) (ht : t ∈ P.scope i) : P.pt i ∈ Y t := by
    by_cases hi : i ∈ P.plan.book.members
    · exact hu t (h.frozen i hi t ht)
    rw [h.current i hi] at ht
    rw [eq t ht]
    exact h.in_closure i t ht
  obtain ⟨Q,a,st,cont,cov,gap⟩ := h.recover final land tu hb hu pts hc
  have sub := final.subset
  have cont' : Q.Contacts D η V b Y B :=
    { cont with point := fun i hi t ht => closure_mono (hu t) (cont.point i hi t ht) }
  refine ⟨B,sub,comm,Q,a,⟨st,cont',fun t ht => h.live t (sub ht),?_,?_,comm.weak⟩,cov,gap⟩
  · intro t ht
    rw [eq t (sub ht)]
    exact (h.minima t (sub ht)).closure_eq
  intro s hs t ht
  rw [eq s (sub hs),eq t (sub ht),h.common s (sub hs) t (sub ht)]

#print axioms normalize
end Frame
end File
end UE.Game.Nested
