import UniformEquilibrium.NestedBlend
import UniformEquilibrium.NestedSites
import UniformEquilibrium.NestedNormalize

/-! Move the minima, retaining the account, all exterior labels and
the sites of all activated players. -/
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


abbrev Params (I : Type) := (I → ℝ) × (I → I → ℝ)

def shift (P : File I S) (F : (I → ℝ) → ℝ) (p : Params I) : Scheme I S where
  book := P.plan.book
  low i := if i ∈ P.plan.book.members then P.plan.low i
    else excess (P.scope i) p.1 (P.label i) i
  high i := excess (P.scope i) p.1 (P.label i) i
  ray := P.plan.ray
  row i := if i ∈ P.plan.book.members then P.plan.row i
    else weights F (p.2 i) i P.plan.book.seed
  seed_nonneg := P.plan.seed_nonneg
  row_nonneg i := by
    split
    · exact P.plan.row_nonneg i
    exact weights_nonneg _ _ _ (P.plan.seed_nonneg i)
  diagonal i := by
    split
    · exact P.plan.diagonal i
    exact weights_self _ _ _ _

omit [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem shift_family (P : File I S) (smooth : ContDiff ℝ ∞ F) : Scheme.Family (P.shift F) := by
  have hc (i : I) (t : S) :
      Continuous (fun p : Params I => excess (P.scope i) p.1 (P.label i) i t) := by
    by_cases ht : t ∈ P.scope i
    · simp only [excess,ht,↓reduceIte]
      exact continuous_const
    simp only [excess,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp only [shift]; exact continuous_const,?_,hc,
    fun _ _ => by simp only [shift]; exact continuous_const,?_⟩
  · intro i t
    by_cases hi : i ∈ P.plan.book.members
    · simp only [shift,hi,↓reduceIte]
      exact continuous_const
    simpa only [shift,hi,↓reduceIte] using hc i t
  intro i j
  by_cases hi : i ∈ P.plan.book.members
  · simp only [shift,hi,↓reduceIte]
    exact continuous_const
  simp only [shift,hi,↓reduceIte]
  exact (continuous_apply j).comp ((continuous_weights smooth i P.plan.book.seed).comp
    ((continuous_apply i).comp continuous_snd))

structure Position (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (w α : I → ℝ) (C : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop extends P.State D η U w C v g where
  le : α ≤ w
  reg : Region D η c V C α
  comm : G.WeakComm D.m α η C
  minima : ∀ t ∈ C, Minima (U t) α
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  gaps : P.Gaps G V b C g

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (hs : s ∈ C) (hy : Sites D η V b U α C P.plan y)
include h

theorem fixed (i : I) (hi : i ∈ P.plan.book.members) : w i = α i := by
  obtain ⟨t,ht⟩ := h.ne
  exact le_antisymm ((h.toState.tight i hi t ht).trans_le (h.reg.box t ht i).1) (h.le i)

theorem keep_low (i : I) (hi : i ∈ P.plan.book.members) :
    (P.shift F (α,y)).low i = Scheme.delta D.m η α i := by
  change (if i ∈ P.plan.book.members then P.plan.low i else _) = _
  rw [ite_eq_left hi,h.toState.low i hi]
  funext t
  simp [Scheme.delta,h.fixed i hi]

theorem keep_high (i : I) (hi : i ∈ P.plan.book.members) :
    (P.shift F (α,y)).high i = P.plan.high i := by
  funext t
  simp only [shift,excess,h.toState.high,h.fixed i hi]

theorem correct : (P.shift F (α,y)).Correct D.m η α C := by
  refine ⟨fun i hi t ht => by rw [← h.fixed i hi]; exact h.ready.tight i hi t ht,
    ?_,h.ready.ray,?_,?_⟩
  · intro i t ht
    have hz : (P.shift F (α,y)).high i t = 0 := ite_eq_left (h.sub i ht)
    refine ⟨?_,hz,(h.ready.vanish i t ht).2.2⟩
    by_cases hi : i ∈ P.plan.book.members
    · simpa only [shift,hi,↓reduceIte] using (h.ready.vanish i t ht).1
    exact (congrFun (ite_eq_right hi) t).trans hz
  · intro i t
    by_cases hi : i ∈ P.plan.book.members
    · rw [h.keep_high i hi,← h.fixed i hi]
      simpa only [shift,hi,↓reduceIte] using h.ready.floor i t
    simp only [shift,hi,↓reduceIte,excess,le_refl,and_true]
    split
    · rename_i ht
      rw [h.current i hi] at ht
      linarith only [(h.reg.box t ht i).1]
    linarith only [((h.inputs i).box h.reg.land.small.1.le t i).1]
  intro i hi t
  change i ∈ P.plan.book.members at hi
  rw [h.keep_high i hi]
  simpa only [shift,hi,↓reduceIte] using h.ready.limits i hi t

include hs hy in
theorem supported : (P.shift (V s) (α,y)).Supported := by
  intro i hi k
  by_cases hk : k ∈ P.plan.book.members
  · simpa only [shift,hk,↓reduceIte] using h.ready.sup i hi k
  simpa only [shift,hk,↓reduceIte] using hy.zero k hk i hi s hs

include hs hy in
theorem owner' (i : I) (hi : i ∉ P.plan.book.members) :
    Owner D η c V b C α (P.shift (V s) (α,y)) i (y i) := by
  have le := (h.minima s hs).lower _ (hy.point i hi s hs)
  have up := (hy.facing i hi s hs).box.2
  refine ⟨(h.reg.at_label le up).contact,hy.height i hi,le,hy.owner i hi,
    fun t ht j => (h.reg.box t ht j).1,hy.facing i hi,?_,hi,h.supported hs hy,?_,h.keep_low⟩
  · intro t ht
    simpa only [shift,hi,↓reduceIte] using
      weights_congr (h.reg.common_above hs ht le up) i P.plan.book.seed
  intro j hj t ht
  exact (h.toState.tight j hj t ht).symm.trans (h.fixed j hj)

end Position
end File
end UE.Game.Nested
