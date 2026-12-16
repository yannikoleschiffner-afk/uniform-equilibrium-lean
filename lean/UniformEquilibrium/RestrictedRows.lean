import UniformEquilibrium.BasicImports
import UniformEquilibrium.Switching

/-! Restricted rows (Section 7 of the paper). Low restrictions may omit actions.
The graph is drawn only using the intersection of retained actions. -/
noncomputable section
namespace UE.Switching
open Finset
variable {S D A : Type} [DecidableEq S] [DecidableEq D] [DecidableEq A]

structure Row (S A : Type) where
  acts : Finset A
  target : A → S
  highOne : Bool

namespace Row
variable (r : Row S A)

def One (X : Finset S) : Prop :=
  if r.highOne then ∃ a ∈ r.acts, r.target a ∈ X else ∀ a ∈ r.acts, r.target a ∈ X

/-- All retained actions land in the tested block. All actions going
to high targets must be retained, including actions of zero mass. -/
def Witness (X E : Finset S) (L : Finset A) : Prop :=
  L.Nonempty ∧ L ⊆ r.acts ∧ (∀ a ∈ L, r.target a ∈ E) ∧
  ∀ a ∈ r.acts, (r.target a ∈ X ↔ r.highOne = true) → a ∈ L

variable {X Y E K : Finset S} {L M : Finset A}

omit [DecidableEq S] [DecidableEq A] in
theorem mono (xy : X ⊆ Y) (h : r.One X) : r.One Y := by
  unfold One at *
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side] at h ⊢
    obtain ⟨a, ha, hx⟩ := h
    exact ⟨a, ha, xy hx⟩
  · simp only [ite_eq_right side] at h ⊢
    exact fun a ha => xy (h a ha)

omit [DecidableEq A] in
theorem force_zero (dis : Disjoint E X) (w : r.Witness X E L) :
    r.One (X ∪ E) ∧ ¬r.One X := by
  obtain ⟨⟨a, ha⟩, sub, land, keep⟩ := w
  have out := disjoint_left.mp dis (land a ha)
  unfold One
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side]
    refine ⟨⟨a, sub ha, mem_union_right _ (land a ha)⟩, ?_⟩
    rintro ⟨b, hb, bx⟩
    exact disjoint_left.mp dis (land b (keep b hb (iff_of_true bx side))) bx
  · simp only [ite_eq_right side]
    refine ⟨?_, fun all => out (all a (sub ha))⟩
    intro b hb
    by_cases bx : r.target b ∈ X
    · exact mem_union_left _ bx
    · exact mem_union_right _ (land b (keep b hb (iff_of_false bx side)))

omit [DecidableEq A] in
theorem force_one (ky : K ⊆ Y) (w : r.Witness Y K M) :
    r.One Y ∧ ¬r.One (Y \ K) := by
  obtain ⟨⟨a, ha⟩, sub, land, keep⟩ := w
  unfold One
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side]
    refine ⟨⟨a, sub ha, ky (land a ha)⟩, ?_⟩
    rintro ⟨b, hb, hy⟩
    obtain ⟨by', bk⟩ := mem_sdiff.mp hy
    exact bk (land b (keep b hb (iff_of_true by' side)))
  · simp only [ite_eq_right side]
    refine ⟨?_, fun all => (mem_sdiff.mp (all a (sub ha))).2 (land a ha)⟩
    intro b hb
    by_contra miss
    exact miss (ky (land b (keep b hb (iff_of_false miss side))))

theorem retained (ey : E ⊆ Y \ X) (ky : K ⊆ Y \ X)
    (w : r.Witness X E L) (v : r.Witness Y K M) :
    (L ∩ M).Nonempty ∧ (L ∩ M = if r.highOne then L else M) ∧
      ∀ a ∈ L ∩ M, r.target a ∈ E ∩ K := by
  refine ⟨?_, ?_, fun a ha => mem_inter.mpr
    ⟨w.2.2.1 a (mem_inter.mp ha).1, v.2.2.1 a (mem_inter.mp ha).2⟩⟩
  · by_cases side : r.highOne = true
    · obtain ⟨a, ha⟩ := w.1
      exact ⟨a, mem_inter.mpr ⟨ha, v.2.2.2 a (w.2.1 ha)
        (iff_of_true (mem_sdiff.mp (ey (w.2.2.1 a ha))).1 side)⟩⟩
    · obtain ⟨a, ha⟩ := v.1
      exact ⟨a, mem_inter.mpr ⟨w.2.2.2 a (v.2.1 ha)
        (iff_of_false (mem_sdiff.mp (ky (v.2.2.1 a ha))).2 side), ha⟩⟩
  · split
    · next side =>
      exact inter_eq_left.mpr fun a ha => v.2.2.2 a (w.2.1 ha)
        (iff_of_true (mem_sdiff.mp (ey (w.2.2.1 a ha))).1 side)
    · next side =>
      exact inter_eq_right.mpr fun a ha => w.2.2.2 a (v.2.1 ha)
        (iff_of_false (mem_sdiff.mp (ky (v.2.2.1 a ha))).2 side)
end Row

def ClosedUnder (r : S → S → Prop) (C : Finset S) : Prop :=
  ∀ s ∈ C, ∀ t, r s t → t ∈ C

def Bottom (r : S → S → Prop) (C : Finset S) : Prop :=
  C.Nonempty ∧ ClosedUnder r C ∧ ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen r s t

omit [DecidableEq S] in
theorem bottom_exists (r : S → S → Prop) {B : Finset S} (ne : B.Nonempty)
    (closed : ClosedUnder r B) : ∃ C ⊆ B, Bottom r C := by
  classical
  let candidates := B.powerset.filter fun C => C.Nonempty ∧ ClosedUnder r C
  have mem : B ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ne, closed⟩
  obtain ⟨C, hc, smallest⟩ := exists_min_image candidates card ⟨B, mem⟩
  obtain ⟨cb, nc, cc⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp cb
  refine ⟨C, sub, nc, cc, fun s hs t ht => ?_⟩
  let R := C.filter fun u => Relation.ReflTransGen r s u
  have rc : R ⊆ C := filter_subset _ _
  have ok : R ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_trans rc sub),
      ⟨s, mem_filter.mpr ⟨hs, Relation.ReflTransGen.refl⟩⟩, ?_⟩
    intro x hx y hxy
    exact mem_filter.mpr ⟨cc x (rc hx) y hxy, (mem_filter.mp hx).2.tail hxy⟩
  have eq := eq_of_subset_of_card_le rc (smallest R ok)
  have tr : t ∈ R := eq.symm ▸ ht
  exact (mem_filter.mp tr).2

structure System (S D A : Type) [DecidableEq S] [DecidableEq D] [DecidableEq A] where
  N : S → ℝ
  p : S → ℝ
  top : S → Finset D
  row : S → D → Row S A
  families : S → Finset S → Finset S → Finset D
  keep : S → Finset S → Finset S → D → Finset A
  valid : ∀ {s X E d}, s ∈ E → (Disjoint E X ∨ E ⊆ X) → d ∈ families s X E →
    d ∈ top s ∧ (row s d).Witness X E (keep s X E d)

namespace System
variable (a : System S D A)

def arc (X Y E K : Finset S) (s t : S) : Prop :=
  ∃ d ∈ a.families s X E ∩ a.families s Y K,
    ∃ b ∈ a.keep s X E d ∩ a.keep s Y K d, (a.row s d).target b = t

/-- Input required of the analytic persistence argument on a sink component. -/
def NoPersistentOverlap : Prop :=
  ∀ {X Y E K : Finset S}, X ⊆ Y → E ⊆ Y \ X → K ⊆ Y \ X →
    ∀ C ⊆ E ∩ K, Bottom (a.arc X Y E K) C →
      ∃ s ∈ C, ((a.families s X E ∩ a.families s Y K).card : ℝ) < a.N s

open Classical in
def ones (s : S) (X : Finset S) := (a.top s).filter fun d => (a.row s d).One X

open Classical in
def data (h : a.NoPersistentOverlap) : Data S D where
  N := a.N
  p := a.p
  rows := a.ones
  mono s _ _ xy d hd := mem_filter.mpr
    ⟨(mem_filter.mp hd).1, (a.row s d).mono xy (mem_filter.mp hd).2⟩
  lo := a.families
  hi := a.families
  forceLo := by
    intro s X E se dis d hd
    obtain ⟨top, w⟩ := a.valid se (.inl dis) hd
    obtain ⟨yes, no⟩ := (a.row s d).force_zero dis w
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨top, yes⟩, fun m => no (mem_filter.mp m).2⟩
  forceHi := by
    intro s Y K sk sub d hd
    obtain ⟨top, v⟩ := a.valid sk (.inr sub) hd
    obtain ⟨yes, no⟩ := (a.row s d).force_one sub v
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨top, yes⟩, fun m => no (mem_filter.mp m).2⟩
  overlap := by
    intro X Y E K xy ey ky ne
    have closed : ClosedUnder (a.arc X Y E K) (E ∩ K) := by
      rintro s hs t ⟨d, hd, b, hb, rfl⟩
      obtain ⟨se, sk⟩ := mem_inter.mp hs
      obtain ⟨dl, dr⟩ := mem_inter.mp hd
      have w := (a.valid se (.inl (subset_sdiff.mp ey).2) dl).2
      have v := (a.valid sk (.inr (subset_sdiff.mp ky).1) dr).2
      exact ((a.row s d).retained ey ky w v).2.2 b hb
    obtain ⟨C, sub, bot⟩ := bottom_exists _ ne closed
    obtain ⟨s, sc, small⟩ := h xy ey ky C sub bot
    exact ⟨s, sub sc, small⟩

theorem select [Fintype S] (h : a.NoPersistentOverlap) :
    ∃ X, (a.data h).LowOK X ∧ (a.data h).HighOK X ∧ ∀ s, 0 < (a.data h).selected s X :=
  (a.data h).binary

#print axioms select
#print axioms Row.retained
end System
end UE.Switching
