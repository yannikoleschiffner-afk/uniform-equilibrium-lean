import UniformEquilibrium.NestedAdvance

/-! The neighborhood comparison uses one and the same cutoff for
all admissible systems with the given account and gap. -/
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

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (hs : s ∈ C) (hy : Sites D η V b U α C P.plan y)
include h

include hs hy in
theorem ok : (P.shift (V s) (α,y)).Ready G D.m η α C g := by
  let L := P.shift (V s) (α,y)
  have sup := h.supported hs hy
  refine ⟨h.correct,sup,h.ready.valid.weaken h.le,?_,h.ready.gap⟩
  intro i
  by_cases hi : i ∈ P.plan.book.members
  · refine ((h.ready.rates i).mono (Subset.refl _) h.le).transfer
      (ite_eq_left hi) rfl (h.keep_high i hi) ?_
    intro j _ hn
    have hj : j ∈ P.plan.book.members := by_contra fun no => hn (h.ready.sup j no i)
    simp [shift,hj]
  intro t ht x hx a hz
  have he : L.ray i = outside C := h.toState.strong i hi
  have hhi : L.high i = excess C α (P.label i) i := by
    simp only [L,shift,h.current i hi]
  change (G.response x i a).mean (L.high i) = 0 at hz
  rw [hhi] at hz
  change (∑ j, L.row i j * L.pay i (G.response x i a) j) ≤ -g * (G.response x i a).mean (L.ray i)
  rw [he,← sup.sum,Scheme.value L i _ hi]
  exact ((h.owner' hs hy i hi).estimate (h.inputs i) ht hx hz).trans
    (SharedContact.direct_gap _ (h.gaps i hi))

theorem bounded : (P.shift F (α,y)).Bounded (2 * (G.B+1)) := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  intro i t
  change excess (P.scope i) α (P.label i) i t ≤ _
  unfold excess
  split
  · linarith only [G.nonneg]
  have hv := ((h.inputs i).box h.reg.land.small.1.le t i).2
  have hl := (abs_le.mp (D.box_abs h.reg.land.small.2.le (h.reg.box s₀ hs₀) i)).1
  linarith only [hv,hl]

include hs hy in
theorem local_index {t : S} (ht : t ∈ C) :
    ∀ᶠ p in 𝓝 ((α,y) : Params I),
      ∀ a W, P.Position D η c V a W w p.1 C v g → Sites D η V a W p.1 C P.plan p.2 →
        ∀ n : ℝ, ((P.shift (V s) p).Carries G C t n ↔
          (P.shift (V s) (α,y)).Carries G C t n) := by
  let L := P.shift (V s)
  let Z := {p : Params I | ∃ a W, P.Position D η c V a W w p.1 C v g ∧
    Sites D η V a W p.1 C P.plan p.2}
  have mem : (α,y) ∈ Z := ⟨b,U,h,hy⟩
  have test : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ p ∈ Z,
      ((L p).game r hr).Tested G C t := by
    have hm : 0 ≤ 2 * (G.B+1) := by linarith only [G.nonneg]
    filter_upwards [Scheme.common_tests h.ready.valid h.ready.gap hm] with r tests hr p hp
    obtain ⟨a,W,h',hy'⟩ := hp
    have ok := h'.ok hs hy'
    exact tests hr (L p) rfl p.1 h'.le ok.toCorrect (ok.rates.high ok.toCorrect ok.sup h'.bounded) t ht
  have near := Scheme.nearby (β := Prod.fst) (D := D) (η := η)
    (P.shift_family (h.reg.land.potential.smooth s)) ht Z mem
    (fun p hp => by obtain ⟨_,_,h',_⟩ := hp; exact h'.correct) test
  exact near.mono fun _ he a W ha hp => he ⟨a,W,ha,hp⟩

#print axioms local_index
end Position
end File
end UE.Game.Nested
