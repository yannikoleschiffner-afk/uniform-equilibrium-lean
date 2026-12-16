import UniformEquilibrium.NestedIncomingSources
import UniformEquilibrium.NestedIncomingStrict
import UniformEquilibrium.AllocationLift

/-! A weighted obstruction supplies top equilibria. An exit at an
active floor either encounters a strict exterior minmax gap or is
supported on contact labels whose displacement is feasible. -/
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

open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

theorem Scheme.Carries.limit {r : ℝ} (h : L.Carries G C s r) (hp : 0 < r) :
    ∃ x, L.Accumulates G C s x := by
  by_contra! hn
  have hh := Scheme.cover (L := L) (G := G) (s := s) (C := C) (J := ∅)
    (fun _ hm => (notMem_empty _ hm).elim) (fun x hx => (hn x hx).elim)
  obtain ⟨z,hz,hz',pos⟩ := (hh.and (h.and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from
    self_mem_nhdsWithin))).exists
  have he : (L.game z pos).Z G C s = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_,hm,_⟩ := hz pos x hx
    exact notMem_empty _ hm
  have hi := hp.trans_le (hz' pos)
  rw [Device.number,he,ind_empty ((L.game z pos).continuous_score G s)] at hi
  exact lt_irrefl _ hi

namespace Incoming
variable (h : Incoming D η Y α C L scope label y)
include h

omit [∀ s i, Nonempty (A s i)] in
theorem strict_minmax (he : 0 < η) (hx : L.Accumulates G C s x)
    (out : ¬ G.Stays (scope i) (Function.update x i (Discounted.pure d))) :
    G.ordinary s D.m x i d < α i + η := by
  rw [ordinary,← response_mean,← sub_neg]
  let p := G.response x i d
  let g (t : S) := D.m t i - (α i + η)
  have heq : p.mean g = (G.response x i d).mean (fun t => D.m t i) - (α i + η) := by
    unfold g p
    rw [Law.sub,Law.const]
  rw [← heq]
  refine lt_of_lt_of_le ?_ (h.weak hx i d)
  apply Finset.sum_lt_sum
  · intro t _
    exact mul_le_mul_of_nonneg_left ((h.ok.floor i t).1.trans (h.ok.floor i t).2) (p.pos _)
  unfold Stays at out
  push Not at out
  obtain ⟨t,ht,hn⟩ := out
  refine ⟨t,mem_univ _,mul_lt_mul_of_pos_left ?_ ht⟩
  rw [h.high,ite_eq_right hn]
  unfold g
  linarith only [Exterior.lower he (h.ext i) hn i]

theorem lift (F : Phase D η c V a U n w H u W)
    (tu : Completion D η V a U H W Y) (ch : C ⊆ H) (reg : Region D η c V C α)
    (mins : ∀ t ∈ C, Morse.Minima (Y t) α) (hs : s ∈ C)
    (hx : L.Accumulates G C s x) : x ∈ eqSet (G.ordinary s u) := by
  have le := (mins s hs).lower w (F.approach tu (ch hs))
  have top := reg.at_label le (show w ≤ G.high s from fun i => (F.box (ch hs) i).2)
  have floor_eq (j) (hw : w j = D.lo η s j) : α j = w j :=
    (le j).antisymm (hw.trans_le (reg.box s hs j).1)
  refine F.lift tu ch reg mins hs (h.safe hx) ?_ ?_
  · intro i d _
    exact ⟨_,h.mem tu.tuple i,(h.base_excess x i d).le.trans (h.weak hx i d)⟩
  intro i hi d hout
  by_cases out : G.Stays (scope i) (Function.update x i (Discounted.pure d))
  · exfalso
    let v (t : S) := if t ∈ C then tu.tuple.pick t else base scope label y i t
    have hv (t) : v t ∈ Y t := by
      unfold v
      split
      · exact tu.tuple.pick_mem _
      exact h.mem tu.tuple i t ‹_›
    have eq (t) (ht : t ∉ C) (hp : 0 < (G.response x i d).mass t) : v t = y i := by
      rw [show v t = _ from ite_eq_right ht,base,ite_eq_left (out t hp)]
    refine F.no_indifference tu ch top hs (h.safe hx) le hout hv ?_ ?_
    · intro j _ hj p ρ hp ex
      refine (ρ.const 0).symm.le.trans (ρ.mono_support ?_)
      intro t ht
      have off := ex.outside hp t ht
      have ht' := ex t
      rw [ite_eq_right off] at ht'
      rw [offset,eq t off ((mul_pos hp ht).trans_eq ht'.symm)]
      exact sub_nonneg.mpr ((floor_eq j hj).symm.le.trans (h.above i j))
    refine (Law.congr_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0)
    intro t ht
    by_cases hn : t ∈ C
    · exact ite_eq_left hn
    rw [ite_eq_right hn,eq t hn ht,h.owner,floor_eq i hi,sub_self]
  have lt := h.strict_minmax F.land.small.1 hx out
  rwa [floor_eq i hi,hi,Data.lo,sub_add_cancel] at lt

#print axioms lift
end Incoming

theorem HasIncoming.lift (ha : HasIncoming D η V a Y C)
    (F : Phase D η c V a U n w H u W)
    (tu : Completion D η V a U H W Y) (hp : ∀ s, ¬ G.Statewise s → 0 < tu.tuple.N s)
    (ch : C ⊆ H) (ne : C.Nonempty) :
    (∀ s ∈ C, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3*η) C := by
  obtain ⟨_,α,L,scope,label,y,h,mins,comm,tests⟩ := ha
  have reg : Region D η c V C α := by
    refine comm.region F.land (fun t ht => F.unsolved t (ch ht)) ?_
    intro t ht
    rw [Data.box_eq]
    exact (mins t ht).bounds (fun x hx =>
      (part_subset ((tu.tuple t).2 (F.unsolved t (ch ht))) hx).1)
  constructor
  · intro s hs
    obtain ⟨x,hx⟩ := (tests s hs).2.limit (hp s (F.unsolved _ (ch hs)))
    exact ⟨x,h.lift F tu ch reg mins hs hx,(h.safe hx).1.mono ch⟩
  obtain ⟨s,hs⟩ := ne
  exact reg.comm.raise (fun i => add_le_add_left ((mins s hs).lower w (F.approach tu (ch hs)) i) _)

#print axioms HasIncoming.lift
end UE.Game.Nested
