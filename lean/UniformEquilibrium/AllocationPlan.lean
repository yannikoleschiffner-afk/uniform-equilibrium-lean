import UniformEquilibrium.AllocationStep

/-! A binary block can be frozen after any choice passing the switching
tests. In particular there is always a choice preserving positivity alone. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

namespace Phase

variable {F : Phase D η c V a U n w H u W} {X Y : Finset S}

/-- Every pending state has a top equilibrium. -/
def AllTop (_F : Phase D η c V a U n w H u W) : Prop :=
  ∀ s ∈ H, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x

def Birth (F : Phase D η c V a U n w H u W) (R : Finset S) : Prop :=
  Block D η c V H R a w u ∧ (∀ t ∈ R, U t = {w}) ∧ F.AllTop

structure Switch (F : Phase D η c V a U n w H u W) (R : Finset S) where
  block : Block D η c V H R a w u
  top : F.AllTop
  e : I → ℝ
  pos : S → Set (I → ℝ)
  neg : S → Set (I → ℝ)
  down : ∀ s ∈ R, Down D η V s w e
  poles : ∀ s ∈ R, Poles (V s) (D.lo η s) (G.high s) a w e (pos s) (neg s)
  ne : ∀ s ∈ R, pos s ≠ neg s
  union_eq : ∀ s ∈ R, U s = closure (pos s) ∪ closure (neg s)
  J : ∀ t, Finset (∀ i, Finset (A t i))
  fam : ∀ s ∈ R, block.Family s e (J s)
  q : S → ℝ
  z₁ : I → ℝ
  z₀ : I → ℝ
  inside : ∀ s ∈ R, z₁ ∈ pos s ∧ z₀ ∈ neg s ∧ ∀ i,
    (D.lo η s i < z₁ i ∧ z₁ i < G.high s i) ∧ (D.lo η s i < z₀ i ∧ z₀ i < G.high s i)
  order : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)
  rule : ∀ X, F.window ∈ 𝓝 (Block.paint R X z₁ z₀ u) ∧
    ∀ᶠ v in 𝓝 (Block.paint R X z₁ z₀ u), D.Inputs η v →
      (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) → ∀ s ∈ R,
      G.allocation s v (pos s) = q s + G.switchCount s e (J s) X ∧
      G.allocation s v (neg s) = n s - (q s + G.switchCount s e (J s) X)

theorem split (F : Phase D η c V a U n w H u W)
    (ht : F.AllTop) (B : Block D η c V H R a w u) :
    F.Birth R ∨ Nonempty (F.Switch R) := by
  rcases B.forks F.event.upper (fun _ hs => F.pending _ (B.sub hs)) with hb | ⟨e,P,N,h⟩
  · exact Or.inl ⟨B,hb,ht⟩
  have hd (s) (hs : s ∈ R) := (h s hs).1
  have hp (s) (hs : s ∈ R) := (h s hs).2.1
  have hn (s) (hs : s ∈ R) := (h s hs).2.2.1
  have he (s) (hs : s ∈ R) := (h s hs).2.2.2
  choose! J hJ using fun s hs => B.rectangles hs (hd s hs)
  obtain ⟨q,z₁,z₀,hi,ho,hr⟩ := B.binary hJ hp hn (Q := F.window) F.stable
  refine Or.inr ⟨⟨B,ht,e,P,N,hd,hp,hn,he,J,hJ,q,z₁,z₀,hi,ho,fun X => ⟨(hr X).1,?_⟩⟩⟩
  filter_upwards [(hr X).2] with v hv hv' hw s hs
  rw [F.worth s (F.unsolved _ (B.sub hs)),he s hs]
  exact hv hv' hw s hs

namespace Switch
variable (L : F.Switch R)

def rowValue (s : S) (X : Finset S) := L.q s + G.switchCount s L.e (L.J s) X

def value (s : S) (X : Finset S) :=
  if s ∈ X then L.rowValue s X else n s - L.rowValue s X

def side (X : Finset S) (s : S) := if s ∈ X then L.pos s else L.neg s

def labels (X : Finset S) := Block.paint R X L.z₁ L.z₀ u

theorem mono (s : S) (h : X ⊆ Y) : L.rowValue s X ≤ L.rowValue s Y := by
  unfold rowValue
  apply add_le_add_right
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro M hm
  obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hm,(G.switchRow s L.e M).mono h hx⟩

theorem positive :
    ∃ X ⊆ R, ∀ s ∈ R, 0 < L.value s X := by
  let Good (X : Finset S) := X ⊆ R ∧ ∀ s ∈ X, 0 < L.rowValue s X
  obtain ⟨X,hx,hmax⟩ := Finset.exists_max_image (R.powerset.filter Good) Finset.card
    ⟨∅,by simp [Good]⟩
  obtain ⟨hxr,hg⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨X,hxr,fun s hs => ?_⟩
  unfold value
  split
  · exact hg _ ‹_›
  next hn =>
    by_contra! h
    have hpos := F.event.pos _ (F.unsolved _ (L.block.sub hs))
    have hi := Finset.insert_subset_iff.mpr ⟨hs,hxr⟩
    have hgood : Good (insert s X) := by
      refine ⟨hi,fun t ht => lt_of_lt_of_le ?_ (L.mono t (Finset.subset_insert s X))⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hpos.trans_le (sub_nonpos.mp h)
      exact hg t ht
    have hh := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi,hgood⟩)
    rw [Finset.card_insert_of_notMem hn] at hh
    exact (Nat.not_succ_le_self _ hh)

theorem freeze (h : ∀ s ∈ R, 0 < L.value s X) :
    F.Step R (L.labels X) (L.side X) := by
  refine ⟨L.block.bottom.1,L.block.sub,fun t ht => by simp [labels,Block.paint,ht],
    (L.rule X).1,?_,?_⟩
  · intro s hs
    rw [L.union_eq s hs]
    by_cases hX : s ∈ X
    · simp only [side,labels,Block.paint,hs,hX,↓reduceIte]
      exact ⟨(L.poles _ hs).plus,Set.subset_union_left,(L.inside _ hs).1,
        fun i => ((L.inside _ hs).2.2 i).1.1⟩
    simp only [side,labels,Block.paint,hs,hX,↓reduceIte]
    exact ⟨(L.poles _ hs).minus,Set.subset_union_right,(L.inside _ hs).2.1,
      fun i => ((L.inside _ hs).2.2 i).2.1⟩
  filter_upwards [(L.rule X).2] with v hv hi hw s hs
  obtain ⟨hp,hn⟩ := hv hi (fun t ht => by rw [hw t ht]; simp [labels,Block.paint,ht]) s hs
  by_cases hx : s ∈ X <;> simpa only [side,value,rowValue,hx,↓reduceIte,hp,hn] using h s hs

#print axioms positive
#print axioms freeze
end Switch
end Phase
end UE.Game
