import UniformEquilibrium.NestedMoveLabels

/-! Restore the canonical contact data after changing the member set.
At a first contact, just the frozen points may need the closed upper
components. The moving exterior labels end inside the strict components. -/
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

namespace File.Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)

def rebuild (P : File I S) (R : Scheme I S) (α : I → ℝ) (C : Finset S)
    (d : I → S → I → ℝ) : File I S where
  plan := R.rebase (increments C α d) (outside C)
  scope i := if i ∈ R.book.members then P.scope i else C
  label i := if i ∈ R.book.members then P.label i else d i
  pt := P.pt

include h red

theorem contacts (d : I → S → I → ℝ) :
    (rebuild P R α C d).Contacts D η V b U C := by
  have hn (i : I) (hi : i ∉ R.book.members) : i ∉ P.plan.book.members :=
    fun hu => hi (red.extend hu)
  refine ⟨fun i hi t ht => h.point i (hn _ hi) t (red.subset ht),
    fun i hi t ht => h.facing i (hn _ hi) t (red.subset ht),
    fun i hi t ht => h.height i (hn _ hi) t (red.subset ht),?_⟩
  intro i hi t ht
  change R.row i = weights (V t) (P.pt i) i R.book.seed
  rw [red.row,red.seed,h.row i (hn _ hi) t (red.subset ht)]

theorem state (hu : U ≤ Y)
    (points : ∀ i ∈ R.book.members, ∀ t ∈ P.scope i, P.pt i ∈ Y t)
    (ok : ∀ i, D.Inputs η (d i))
    (ext : ∀ i, i ∉ R.book.members → Guardian.Exterior D η U C (d i))
    (car : ∀ s ∈ C, (R.rebase (increments C α d) (outside C)).Carries G C s (v s))
    (hp : 0 < a₀) (small : a₀ ≤ g)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b-a₀) :
    (rebuild P R α C d).State D η Y α C v a₀ := by
  refine ⟨red.ne,red.subset.trans (red.root.symm ▸ h.root),
    h.restore red ok hp small gap,car,?_,?_,?_,?_,?_,?_,h.owner,h.above,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,hi,↓reduceIte] using red.subset.trans (h.sub i)
    simp [rebuild,hi]
  · intro i t ht
    by_cases hi : i ∈ R.book.members
    · exact h.unsolved i t (by simpa only [rebuild,hi,↓reduceIte] using ht)
    exact h.live t (red.subset (by simpa only [rebuild,hi,↓reduceIte] using ht))
  · intro i
    simp only [rebuild]
    split
    · exact h.inputs i
    exact ok i
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,hi,↓reduceIte] using (h.toState.upper hu).ext i
    simp only [rebuild,hi,↓reduceIte]
    exact fun t ht => ⟨(ext i hi t ht).1,fun hs =>
      ⟨hu t ((ext i hi t ht).2 hs).1,((ext i hi t ht).2 hs).2⟩⟩
  · exact fun i hi => ite_eq_right hi
  · intro i hi t ht
    exact points _ hi t (by
      change i ∈ R.book.members at hi
      simpa only [rebuild,hi,↓reduceIte] using ht)
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,Scheme.rebase,hi,↓reduceIte,red.sameRay] using h.ray i
    simp [rebuild,Scheme.rebase,hi]
  · intro i t
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,Scheme.rebase,hi,↓reduceIte,red.sameHigh] using h.high i t
    simp [rebuild,Scheme.rebase,hi,increments,excess]
  · intro i hi
    change i ∈ R.book.members at hi
    simpa only [rebuild,Scheme.rebase,hi,↓reduceIte] using red.active i hi
  intro i hi
  change i ∉ R.book.members at hi
  simp [rebuild,Scheme.rebase,hi]

include tu land in
theorem recover (hb : 0 < b) (hu : U ≤ Y)
    (points : ∀ i ∈ R.book.members, ∀ t ∈ P.scope i, P.pt i ∈ Y t)
    (full : R.Covered D.m η α C) :
    ∃ Q : File I S, ∃ a₀, Q.State D η Y α C v a₀ ∧ Q.Contacts D η V b U C ∧
      Q.plan.Covered D.m η α C ∧ Q.Gaps G V b C a₀ := by
  obtain ⟨d,ok,ext,car⟩ := h.move_labels red land tu
  have ev : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, i ∉ R.book.members →
      ∀ t ∉ C, G.live V t (d i t) ≤ b-a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    have lt := exterior_height tu hb (ext i hi) t ht
    filter_upwards [eventually_lt_nhds (sub_pos.mpr lt)] with a ha
    linarith only [ha]
  have ok' : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ g ∧
      ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b-a :=
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
      (((show ∀ᶠ a : ℝ in 𝓝 0, a ≤ g from ge_mem_nhds h.ready.gap).and ev).filter_mono nhdsWithin_le_nhds)
  obtain ⟨a,ha,small,le⟩ := ok'.exists
  refine ⟨_,a,h.state red hu points ok ext car ha small le,h.contacts red d,full,?_⟩
  intro i hi t ht
  change i ∉ R.book.members at hi
  simpa only [rebuild,hi,↓reduceIte] using le i hi t ht

#print axioms recover
end File.Frame
end UE.Game.Nested
