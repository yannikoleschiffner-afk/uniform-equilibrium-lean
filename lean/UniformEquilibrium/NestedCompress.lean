import UniformEquilibrium.NestedLink
import UniformEquilibrium.BranchGraph

/-! Resolve all first contacts at one level and take a bottom class.
Old contact labels and all owner rows are left in place until the last
contraction. The number of inactive coordinates strictly decreases at
each activation, even if the state set stays unchanged. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}
variable {H : Finset S} {d : I → S → ℝ} {e : S → ℝ}

variable [∀ s i, Nonempty (A s i)] {v : S → ℝ}

def Covered (L : Scheme I S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) :=
  ∀ i, i ∉ L.book.members → ∀ t ∈ C, m t i < α i + η

structure Reduced (L R : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ)
    (α : I → ℝ) (H C : Finset S) (g : ℝ) (v : S → ℝ) : Prop
    extends R.Link G m η α H C g where
  ne : C.Nonempty
  root : R.book.root = L.book.root
  seed : R.book.seed = L.book.seed
  row : R.row = L.row
  sameHigh : R.high = L.high
  sameRay : R.ray = L.ray
  extend : L.book.members ⊆ R.book.members
  active : ∀ i ∈ R.book.members, R.low i = delta m η α i
  idle : ∀ i, i ∉ R.book.members → R.low i = R.high i
  carries : ∀ s ∈ C, R.Carries G C s (v s)

theorem Ready.reduction (h : L.Ready G D.m η α H g) (hne : H.Nonempty)
    (on' : ∀ i ∈ L.book.members, L.low i = delta D.m η α i)
    (off : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (car : ∀ s ∈ H, L.Carries G H s (v s)) :
    Reduced L L G D.m η α H H g v :=
  ⟨h.refl,hne,rfl,rfl,rfl,rfl,rfl,Subset.refl _,on',off,car⟩

namespace Reduced
variable (h : Reduced L R G D.m η α H C g v)
include h

theorem neutral {κ : ℝ} (bot : Bottom (G.Edge D.m α κ C) C B)
    (lt : η < κ) : Reduced L R G D.m η α H B g v :=
  ⟨h.toLink.neutral bot lt,bot.1,h.root,h.seed,h.row,h.sameHigh,h.sameRay,h.extend,h.active,h.idle,
    fun s hs => neutral_carries h.toCorrect bot lt hs (h.carries s (bot.2.1 hs))⟩

theorem step (hB : B.Nonempty) (cut : R.Cut G D.m η α C B g k)
    (bound : ∀ t ∈ H, D.m t k ≤ α k + η) :
    Reduced L (R.add C k (delta D.m η α k)) G D.m η α H B g v := by
  refine ⟨h.toLink.add cut bound,hB,h.root,h.seed,h.row,h.sameHigh,h.sameRay,
    h.extend.trans (subset_insert _ _),?_,?_,fun s hs =>
      cut.transfer hs (h.carries s (cut.sub hs))⟩
  · intro i hi
    by_cases he : i = k
    · subst i
      exact Function.update_self _ _ _
    exact (Function.update_of_ne he _ _).trans (h.active i ((mem_insert.mp hi).resolve_left he))
  intro i hi
  have hne : i ≠ k := fun he => hi (mem_insert.mpr (.inl he))
  have hni : i ∉ R.book.members := fun h' => hi (mem_insert_of_mem h')
  exact (Function.update_of_ne hne _ _).trans (h.idle i hni)

omit h in
theorem complete {R : Scheme I S} {C : Finset S} (h : Reduced L R G D.m η α H C g v) (bound : ∀ t ∈ H, ∀ i, D.m t i ≤ α i + η) :
    ∃ B R', Reduced L R' G D.m η α H B g v ∧ R'.Covered D.m η α B := by
  by_cases hc : R.Covered D.m η α C
  · exact ⟨C,R,h,hc⟩
  unfold Covered at hc
  push Not at hc
  obtain ⟨i,hi,t,ht,hmax⟩ := hc
  let B := C.filter fun s => D.m s i = α i + η
  have ne : B.Nonempty := ⟨t,mem_filter.mpr ⟨ht,(bound _ (h.subset ht) i).antisymm hmax⟩⟩
  have cut : R.Cut G D.m η α C B g i := {
    toReady := h.toReady
    free := hi
    scope := fun t => (h.toCorrect.ray i t).2
    sub := filter_subset _ _
    keep := fun t ht => ⟨fun hm => (mem_filter.mp hm).2,fun he => mem_filter.mpr ⟨ht,he⟩⟩
  }
  exact complete (h.step ne cut (fun t ht => bound t ht i)) bound
termination_by Fintype.card I - R.book.members.card
decreasing_by
  change Fintype.card I - (insert i R.book.members).card < _
  have lt := card_lt_card (ssubset_insert hi)
  have size := card_le_univ (insert i R.book.members)
  omega

theorem bottom (he : 0 < η) (hc : R.Covered D.m η α C) :
    ∃ B ⊆ C, Reduced L R G D.m η α H B g v ∧
      R.Covered D.m η α B ∧ G.StrongComm D.m α η B := by
  rcases strongComm_or_cut (G := G) (m := D.m) (α := α) he h.ne with
    ok | ⟨κ,hκ,_,B,sub,bot,ok⟩
  · exact ⟨C,Subset.refl _,h,hc,ok⟩
  exact ⟨B,sub.1,h.neutral bot hκ,fun i hi t ht => hc _ hi _ (sub.1 ht),ok⟩

end Reduced
#print axioms Reduced.complete
end Scheme
end UE.Game.Nested
