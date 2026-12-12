import UniformEquilibrium.NestedMatch
import UniformEquilibrium.BranchUpper

/-! Continuation immediately to the right of either a regular
component or a closed component following the last activation. -/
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
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}
open scoped ContDiff
namespace File


namespace Travel
variable (h : P.Travel D η c V b U w α C v g)
    (strong : G.StrongComm D.m α η C)
    (part : ∀ t ∈ C, closure (U t) ∈ parts (through (V t) (D.lo η t) (G.high t) b))
include h part

omit h [∀ s i, Nonempty (A s i)] in
theorem hit (hu : U ≤ W) (hs : s ∈ C) : (closure (U s) ∩ W s).Nonempty := by
  obtain ⟨z,hz⟩ := part_nonempty (part s hs)
  obtain ⟨x,_,hx⟩ := mem_closure_iff_nhds.mp hz Set.univ univ_mem
  exact ⟨x,subset_closure hx,hu s hx⟩

include strong
theorem ahead :
    ∀ᶠ r in 𝓝[>] b, ∀ W, D.Tuple η V r W → U ≤ W →
      ∃ β, P.Position D η c V r W w β C v g ∧ P.plan.Covered D.m η β C := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  let L := closure (U s₀)
  have top (s : S) (hs : s ∈ C) : L ∈ parts (through (V s) (D.lo η s) (G.high s) b) := by
    unfold L
    rw [h.common s₀ hs₀ s hs]
    exact part s hs
  have act (i : I) (hi : i ∈ P.plan.book.members) (s : S) (hs : s ∈ C) :
      α i = D.lo η s i := (h.toPosition.fixed i hi).symm.trans (h.toState.tight i hi s hs)
  have floor : Regular.Floors D η C α := by
    intro s hs i he t ht
    by_cases hi : i ∈ P.plan.book.members
    · exact act i hi t ht
    unfold Data.lo at he
    linarith only [he,h.full i hi s hs]
  have mn : Minima L α := (h.minima s₀ hs₀).closure_eq
  have same := h.reg.upper_common top mn floor
  have floors : ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β → ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      h.reg.land.upper_floors (top s hs) mn
  have near := h.reg.land.upper_near (top s₀ hs₀) mn
    (Q := {β | G.StrongComm D.m β η C}) strong.near
  filter_upwards [self_mem_nhdsWithin,same,floors,near] with r hr hs hf hn W tu sub
  have strict (s : S) (hs : s ∈ C) := (tu s).2 (h.reg.unsolved s hs)
  have meets (s : S) (hs : s ∈ C) : (L ∩ W s).Nonempty := by
    unfold L
    rw [h.common s₀ hs₀ s hs]
    exact hit part sub hs
  have eq (s : S) (hsc : s ∈ C) (t : S) (ht : t ∈ C) : W s = W t :=
    hs s hsc t ht _ (strict s hsc) _ (strict t ht) (meets s hsc) (meets t ht)
  obtain ⟨β,hβ⟩ := part_minima (strict s₀ hs₀)
  have hm (s : S) (hs : s ∈ C) : Minima (W s) β := by rwa [eq s hs s₀ hs₀]
  have comm : G.StrongComm D.m β η C := hn _ (strict s₀ hs₀) (meets s₀ hs₀) β hβ
  have box (s : S) (hs : s ∈ C) : β ∈ D.box η s := by
    rw [Data.box_eq]
    exact (hm s hs).bounds ((part_subset (strict s hs)).trans Set.inter_subset_left)
  have reg := comm.weak.region h.reg.land h.reg.unsolved box
  have le := hβ.le (h.minima s₀ hs₀) (sub s₀)
  refine ⟨β,⟨h.toState.upper sub,le.trans h.le,reg,comm.weak,hm,eq,?_⟩,?_⟩
  · intro i hi t ht
    exact (h.gaps i hi t ht).trans (sub_le_sub (le_of_lt hr) le_rfl)
  intro i hi s hsc
  have lt : D.lo η s i < β i := by
    refine lt_of_le_of_ne (box s hsc i).1 ?_
    intro he
    have old := (hf s hsc _ (strict s hsc) (meets s hsc) β (hm s hsc) i).mp he.symm
    unfold Data.lo at old
    linarith only [old,h.full i hi s hsc]
  unfold Data.lo at lt
  linarith only [lt]

theorem forward :
    ∀ᶠ r in 𝓝[>] b, ∀ W, D.Tuple η V r W → U ≤ W →
      ∃ β, P.Travel D η c V r W w β C v g := by
  by_contra hn
  obtain ⟨r,hr,bad⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp hn).and_eventually (h.ahead strong part))
  have ex (n : ℕ) : ∃ W β, D.Tuple η V (r n) W ∧ U ≤ W ∧
      P.Position D η c V (r n) W w β C v g ∧ P.plan.Covered D.m η β C ∧
        ¬ P.Credit D η V (r n) W β C v := by
    obtain ⟨no,ok⟩ := bad n
    push Not at no
    obtain ⟨W,tu,hu,hno⟩ := no
    obtain ⟨β,p,hc⟩ := ok W tu hu
    exact ⟨W,β,tu,hu,p,hc,fun cred => hno β ⟨p,hc,cred⟩⟩
  choose X β tu hu pos cov no using ex
  have app (t : S) (ht : t ∈ C) : Approaches (fun n => X n t) atTop (U t) := by
    have smooth := h.reg.land.potential.smooth
    have ha : Approaches (fun n => X n t) atTop (closure (U t)) :=
      approaches_above (smooth t).continuous (part t ht)
        (h.reg.land.generic.finite_through smooth t b) hr (Eventually.of_forall fun n =>
          ⟨(tu n t).2 (h.reg.unsolved t ht),hit part (hu n) ht⟩)
    exact ⟨fun T ho hu => ha.outer T ho (by rwa [closure_closure]),
      fun y hy => ha.inner y (subset_closure hy)⟩
  obtain ⟨n,iff⟩ := (h.toPosition.matching app (hr.mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall tu) (Eventually.of_forall pos) (Eventually.of_forall cov)).exists
  exact no n (iff.mpr h.credit)

#print axioms forward
end Travel
end File
end UE.Game.Nested
