import UniformEquilibrium.NestedCompress
import UniformEquilibrium.NestedMotion
import UniformEquilibrium.NestedIncomingSources
import UniformEquilibrium.BranchGap

/-!
Only the current data need be kept. The account summarizes the older
cuts. A frozen coordinate retains its scope, labels and point, including
the point on every state that has since been deleted from its scope.
-/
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

structure File (I S : Type) where
  plan : Scheme I S
  scope : I → Finset S
  label : I → S → I → ℝ
  pt : I → I → ℝ

namespace File
variable (P : File I S)

structure State (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (v : S → ℝ) (g : ℝ) : Prop where
  ne : C.Nonempty
  root : C ⊆ P.plan.book.root
  ready : P.plan.Ready G D.m η α C g
  carry : ∀ s ∈ C, P.plan.Carries G C s (v s)
  sub : ∀ i, C ⊆ P.scope i
  unsolved : ∀ i t, t ∈ P.scope i → ¬ G.Statewise t
  inputs : ∀ i, D.Inputs η (P.label i)
  ext : ∀ i, Guardian.Exterior D η U (P.scope i) (P.label i)
  current : ∀ i, i ∉ P.plan.book.members → P.scope i = C
  frozen : ∀ i ∈ P.plan.book.members, ∀ t ∈ P.scope i, P.pt i ∈ U t
  owner : ∀ i, P.pt i i = α i
  above : ∀ i, α ≤ P.pt i
  ray : ∀ i, P.plan.ray i = outside (P.scope i)
  high : ∀ i t, P.plan.high i t = if t ∈ P.scope i then 0 else P.label i t i - α i
  low : ∀ i ∈ P.plan.book.members, P.plan.low i = Scheme.delta D.m η α i
  free : ∀ i, i ∉ P.plan.book.members → P.plan.low i = P.plan.high i

structure Contacts (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop where
  point : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, P.pt i ∈ closure (U t)
  facing : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C,
    Facing (V t) (D.lo η t) (G.high t) i (P.pt i)
  height : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, V t (P.pt i) = b
  row : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C,
    P.plan.row i = weights (V t) (P.pt i) i P.plan.book.seed

structure Present (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (v : S → ℝ) (g : ℝ) :
    Prop extends P.State D η U α C v g, P.Contacts D η V b U C where
  live : ∀ t ∈ C, ¬ G.Statewise t
  minima : ∀ t ∈ C, Minima (U t) α
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  comm : G.WeakComm D.m α η C

variable {P}

theorem State.incoming (h : P.State D η U α C v g) :
    Incoming D η U α C P.plan P.scope P.label P.pt := by
  refine ⟨h.ready.toCorrect,h.sub,h.ext,h.current,?_,h.owner,h.above,h.ray,h.high,
    fun i hi t => congrFun (h.low i hi) t,h.free,fun i t ht _ => h.unsolved i t ht⟩
  intro i t ht hn
  by_cases hi : i ∈ P.plan.book.members
  · exact h.frozen _ hi _ ht
  rw [h.current i hi] at ht
  exact (hn ht).elim

theorem State.upper (h : P.State D η U α C v g) (sub : U ≤ W) : P.State D η W α C v g :=
  { h with
    frozen := fun i hi t ht => sub t (h.frozen i hi t ht)
    ext := fun i t ht => ⟨(h.ext i t ht).1,fun hs =>
      ⟨sub t ((h.ext i t ht).2 hs).1,((h.ext i t ht).2 hs).2⟩⟩ }

theorem State.bound (h : P.State D η U α C v g) (t : S) (ht : t ∈ C) (i : I) :
    D.m t i ≤ α i + η :=
  sub_nonpos.mp ((h.ready.floor i t).1.trans_eq (h.ready.vanish i t ht).1)

theorem State.tight (h : P.State D η U α C v g) (i : I) (hi : i ∈ P.plan.book.members)
    (t : S) (ht : t ∈ C) : α i = D.lo η t i := by
  change _ = D.m t i - η
  linarith only [h.ready.tight i hi t ht]

theorem State.strong (h : P.State D η U α C v g) (i : I)
    (hi : i ∉ P.plan.book.members) : P.plan.ray i = outside C := by
  rw [h.ray,h.current i hi]

theorem State.hasIncoming (h : P.State D η U α C v g)
    (tu : D.Tuple η V b U) (hv : ∀ s ∈ C, v s = tu.N s)
    (hm : ∀ s ∈ C, Minima (U s) α) (hc : G.WeakComm D.m α η C) :
    HasIncoming D η V b U C :=
  ⟨tu,α,P.plan,P.scope,P.label,P.pt,h.incoming,hm,hc,fun s hs =>
    ⟨h.ready.passes hs,(hv s hs) ▸ h.carry s hs⟩⟩

theorem Present.region (h : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) : Region D η c V C α := by
  refine h.comm.region land h.live (fun t ht => ?_)
  rw [Data.box_eq]
  exact (h.minima t ht).bounds
    ((part_subset ((tu t).2 (h.live t ht))).trans Set.inter_subset_left)

theorem Present.contact (h : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)
    (i : I) (hi : i ∉ P.plan.book.members) : SharedContact D η c V C (P.pt i) := by
  obtain ⟨s,hs⟩ := h.ne
  exact ((h.region land tu).at_label (h.above i) (h.facing i hi _ hs).box.2).contact

theorem Present.top (h : P.Present D η V b U α C v g)
    (full : P.plan.Covered D.m η α C)
    (box : ∀ s ∈ C, U s = D.box η s) (one : ∀ s ∈ C, v s = 1) : False := by
  have tight (i : I) : i ∈ P.plan.book.members := by
    by_contra hn
    obtain ⟨s,hs⟩ := h.ne
    have low : D.lo η s ∈ D.box η s := by
      rw [Data.box_eq]
      exact ⟨le_rfl,fun j => ((h.minima s hs).bounds (by
        rw [box s hs,Data.box_eq])).1 j |>.trans
          (((h.minima s hs).bounds (by rw [box s hs,Data.box_eq])).2 j)⟩
    rw [← box s hs] at low
    have le : α i ≤ D.m s i - η := (h.minima s hs).lower _ (subset_closure low) i
    linarith only [le,full i hn s hs]
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ C, ∀ hr : 0 < r,
      (P.plan.game r hr).Tested G C s ∧ v s ≤ (P.plan.game r hr).number G C s :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      ((h.ready.passes hs).and (h.carry s hs)).mono fun _ h' hr => ⟨h'.1 hr,h'.2 hr⟩
  obtain ⟨r,hp,hr⟩ := (ev.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  obtain ⟨s,hs,sol⟩ := (h.ready.toCorrect.sound hr).top h.ne
    (fun i => by simpa only [Scheme.game,Scheme.costs,tight i,↓reduceIte] using P.plan.weight_pos hr i)
    (fun s hs => (hp s hs hr).1)
    (fun s hs => ne_of_gt (zero_lt_one.trans_eq (one s hs).symm |>.trans_le (hp s hs hr).2))
  exact h.live s hs sol

#print axioms Present.top
end File
end UE.Game.Nested
