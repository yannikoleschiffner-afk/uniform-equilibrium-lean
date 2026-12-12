import UniformEquilibrium.TopGuardianArrival
import UniformEquilibrium.BranchAscent

/-! Regular ascent with the same rows and the same exterior labels.
At the endpoint all products protecting newly tight controllers pass
the strict tests, before cutting the rows or restricting the states. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {C : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b r : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {F : Choice A}

namespace Certificate
variable (P : Certificate D η U α C J) (R : Regular D η c V a b U W)
include P R

theorem initial : R.Common C a α := by
  intro s hs
  rw [R.left]
  exact ⟨P.minima s hs, P.common s hs⟩

theorem box_at (hr : a ≤ r) (h : R.Common C r β) (s) (hs : s ∈ C) :
    β ∈ D.box η s := by
  rw [Data.box_eq]
  exact (h s hs).1.bounds ((part_subset ((R.tuple hr s).2 (P.active s hs))).trans
    Set.inter_subset_left)

theorem shift (hr : a ≤ r) (h : R.Common C r β) (hs : s ∈ C)
    (hx : Allowed G D.m (ceiling β η) s M x) :
    Allowed G D.m (ceiling α η) s M x := by
  refine hx.move fun k hk => ?_
  have hsub := R.mono le_rfl hr s
  rw [R.left] at hsub
  have cmp := (h s hs).1.le (P.minima s hs) hsub k
  have lo := (P.box_at R hr h _ hs k).1
  unfold ceiling at *
  linarith only [lo,cmp,hk]

theorem back (hr : r ∈ Set.Ico a b) (h : R.Common C r β) (hs : s ∈ C)
    (hx : Allowed G D.m (ceiling α η) s M x) :
    Allowed G D.m (ceiling β η) s M x := by
  refine hx.move fun k hk => ?_
  have eq := (R.floor_eq (P.active s hs) hr (P.initial R s hs).1 (h s hs).1 k).mpr
  unfold ceiling at *
  unfold Data.lo at eq
  linarith only [eq (by linarith only [hk])]

theorem weak_layer (hr : a ≤ r) (h : R.Common C r β)
    (fixed : ClosedTests D η U α C J F β) : Layer G D.m (ceiling β η) C J := by
  have box (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling β η i :=
    sub_le_iff_le_add.mp (P.box_at R hr h _ hs i).1
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  have weak : Weak D η U β C s M x := by
    intro i d hd
    obtain ⟨hu,hh⟩ := fixed s hs M hM i d hd
    exact ⟨_,hu,hh x hx⟩
  exact ⟨box,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,P.outside R.land.small.1 box hs hM hx.1 weak⟩

theorem weak_region (hr : a ≤ r) (h : R.Common C r β)
    (fixed : ClosedTests D η U α C J F β) : Region D η c V C β :=
  (P.weak_layer R hr h fixed).region R.land P.active (P.box_at R hr h) P.connect

variable [∀ s i, Nonempty (A s i)]
theorem restore (hr : r ∈ Set.Ioc a b) (h : R.Common C r β)
    (start : Fixed D η U α C J F α) (fixed : ClosedTests D η U α C J F β) :
    Fixed D η U β C J F β := by
  have reg := P.weak_region R hr.1.le h fixed
  have sub := R.mono le_rfl hr.1.le
  rw [R.left] at sub
  intro s hs M hM i d hd
  obtain ⟨hu,hh⟩ := fixed s hs M hM i d hd
  refine ⟨hu,?_⟩
  intro x hx
  have old := P.shift R hr.1.le h hs hx
  rcases ((P.box hs i).1).eq_or_lt with he | he
  · have eq : β i = α i := ((h s hs).1.le (P.minima s hs) (sub s) i).antisymm
      (he.symm.trans_le (P.box_at R hr.1.le h _ hs i).1)
    simpa only [excess,eq] using (start s hs M hM i d hd).2 x old
  have weak : Weak D η U β C s M x := by
    intro j z hz
    obtain ⟨hv,hh'⟩ := fixed s hs M hM j z hz
    exact ⟨_,hv,hh' x old⟩
  have out := P.outside R.land.small.1
    (fun t ht j => sub_le_iff_le_add.mp (P.box_at R hr.1.le h t ht j).1) hs hM hx.1 weak
  have first := (R.segment le_rfl hr.2 hr.1).strict_top (P.active s hs)
    (P.initial R s hs).1 (h s hs).1 he
  exact (hh x old).lt_of_ne (P.first_contact reg (R.tuple hr.1.le) hs hM
    (h s hs).1 hx out hd first (hu.grow sub))

/-- No states or rows are lost on an open regular interval. The
endpoint is reached in the strict sublevel before branches merge. -/
theorem ascent : ∃ β, Arrival D η W β C J := by
  obtain ⟨s,hs⟩ := P.ne
  obtain ⟨F,start⟩ := P.fixed
  let Q (_ : ℝ) (β : I → ℝ) := Fixed D η U α C J F β
  let T (_ : ℝ) (β : I → ℝ) := Arrival D η W β C J
  suffices hh : ∃ β, R.Common C b β ∧ T b β by
    obtain ⟨β,_,h⟩ := hh
    exact ⟨β,h⟩
  refine (R.ascent (Q := Q) (T := T) P.ne P.active (P.initial R) P.shared start ?_ ?_).2
  · intro r hr β h q
    change Fixed D η U α C J F β at q
    refine ⟨P.weak_region R hr.1 h q.closed,?_⟩
    have tend := R.tendsto_minima_right (P.active s hs) hr (h s hs).1
    filter_upwards [self_mem_nhdsWithin,tend.eventually q.near] with t ht ht' γ hγ
    rw [R.coord_eq (P.active s hs) (hr.1.trans (le_of_lt ht)) (hγ s hs).1] at ht'
    exact ht'
  intro r hr β h prior
  have closed : ClosedTests D η U α C J F β := by
    refine closed_limit (R.tendsto_minima_left (P.active s hs) hr.1 (h s hs).1) ?_
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    obtain ⟨γ,hγ,pre⟩ := prior t ⟨ht.1.le,ht.2⟩
    rw [R.coord_eq (P.active s hs) ht.1.le (hγ s hs).1]
    exact pre
  have fixed := P.restore R hr h start closed
  constructor
  · intro hb t ht M hM i d hd
    exact ⟨(fixed t ht M hM i d hd).1,fun x hx =>
      (fixed t ht M hM i d hd).2 x (P.back R ⟨hr.1.le,hb⟩ h ht hx)⟩
  intro eq
  subst r
  have L := P.weak_layer R hr.1.le h closed
  have level : ∀ t ∈ C, Minima (W t) β ∧ ∀ v ∈ C, W t = W v := by
    simpa only [R.right] using (show ∀ t ∈ C, Minima (R.levels b t) β ∧
      ∀ v ∈ C, R.levels b t = R.levels b v from h)
  refine ⟨P.toNetwork,fun t ht => (level t ht).2,?_,fun t ht => (level t ht).1,
    fun t ht M hM => (L.contact t ht M hM).has_allowed (D.floors.converges D.caps),?_⟩
  · intro t ht
    rw [Data.box_eq]
    exact (part_subset ((R.upper t).2 (P.active t ht))).trans Set.inter_subset_left
  intro t ht M hM x hx i d hd
  obtain ⟨hu,hh⟩ := fixed t ht M hM i d hd
  exact ⟨_,hu.grow R.sub,hh x hx⟩

#print axioms ascent
end Certificate
end UE.Game.Guardian
