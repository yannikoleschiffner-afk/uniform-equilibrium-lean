import UniformEquilibrium.NestedLink

/-! Moving the tests of the still free players to the smaller class.
Their recipient weights vanish, so their own increments are absent
from every weighted sum. -/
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

def rebase (L : Scheme I S) (d : I → S → ℝ) (e : S → ℝ) : Scheme I S :=
  { L with
    low := fun i => if i ∈ L.book.members then L.low i else d i
    high := fun i => if i ∈ L.book.members then L.high i else d i
    ray := fun i => if i ∈ L.book.members then L.ray i else e }

def rawValue (L : Scheme I S) (k : I) (p : Law S) :=
  ∑ i ∈ L.book.members, L.row k i * p.mean (L.low i)

structure Motion (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (H C : Finset S) (g : ℝ)
    (d : I → S → ℝ) (e : S → ℝ) : Prop where
  range : outside H ≤ e ∧ e ≤ outside C
  price : ∀ i, i ∉ L.book.members → ∀ t, m t i - (α i + η) ≤ d i t
  inner : ∀ i, i ∉ L.book.members → ∀ t ∈ C, d i t = 0
  loss : ∀ i, i ∉ L.book.members → ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x →
    ∀ a, (G.response x i a).mean (d i) = 0 →
      L.rawValue i (G.response x i a) ≤ -g * chance G H x i a

omit [Fintype I] in
theorem value (L : Scheme I S) (k : I) (p : Law S) (hk : k ∉ L.book.members) :
    ∑ i ∈ L.book.members, L.row k i * L.pay k p i = L.rawValue k p := by
  refine sum_congr rfl fun i hi => ?_
  simp only [pay,changed,Function.update_of_ne (show i ≠ k from fun he => hk (he ▸ hi))]

omit [Fintype I] in
theorem rebase_value (L : Scheme I S) (k : I) (p : Law S) :
    (L.rebase d e).rawValue k p = L.rawValue k p := by
  refine sum_congr rfl fun i hi => ?_
  simp only [rebase,hi,↓reduceIte]

omit [Fintype I] [Fintype S] in
theorem rebase_sup (h : L.Supported) : (L.rebase d e).Supported := h

omit [Fintype I] [Fintype S] in
theorem rebase_correct (ok : L.Correct m η α C)
    (ray : outside L.book.root ≤ e ∧ e ≤ outside C)
    (price : ∀ i, i ∉ L.book.members → ∀ t, m t i - (α i + η) ≤ d i t)
    (inner : ∀ i, i ∉ L.book.members → ∀ t ∈ C, d i t = 0) :
    (L.rebase d e).Correct m η α C := by
  refine ⟨ok.tight,?_,?_,?_,?_⟩
  · intro i t ht
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.vanish i t ht
    have low : 0 ≤ outside L.book.root t := by unfold outside; split <;> norm_num
    have hz : e t = 0 := le_antisymm ((ray.2 t).trans_eq (ite_eq_left ht)) (low.trans (ray.1 t))
    simp [rebase,hi,inner i hi t ht,hz]
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.ray i t
    simpa only [rebase,hi,↓reduceIte] using And.intro (ray.1 t) (ray.2 t)
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.floor i t
    simp [rebase,hi,price i hi t]
  intro i hi t
  change i ∈ L.book.members at hi
  simpa only [rebase,hi,↓reduceIte] using ok.limits i hi t

theorem rebase_rate (h : L.Rate G m η α C k g) (sup : L.Supported)
    (hk : k ∈ L.book.members) : (L.rebase d e).Rate G m η α C k g := by
  refine h.transfer rfl (ite_eq_left hk) (ite_eq_left hk) ?_
  intro i _ hn
  have hi : i ∈ L.book.members := by_contra fun no => hn (sup i no k)
  simp [rebase,hi]

namespace Link
variable (h : L.Link G m η α H C g) (hr : H ⊆ L.book.root)
    (z : L.Motion G m η α H C g d e)

include h hr z in
theorem correct : (L.rebase d e).Correct m η α C :=
  rebase_correct h.toCorrect ⟨(outside_antitone hr).trans z.range.1,z.range.2⟩ z.price z.inner

include h in
theorem test_low (hm : L.Bounded M) (i : I) (hi : i ∈ L.book.members) (p : Law S) :
    p.mean (L.low i) ≤ M * p.mean (outside H) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ H
  · simpa [outside,ht] using h.sign i hi t ht
  simpa [outside,ht] using (h.floor i t).2.trans (hm i t)

include h hr z in
theorem high (hM : 0 ≤ M) (hm : L.Bounded M) :
    (L.rebase d e).High G m η α C g M := by
  intro s hs x hx k a pos zero
  let p := G.response x k a
  by_cases hk : k ∈ L.book.members
  · refine standard pos ?_ ?_
    · rw [(rebase_sup h.sup).sum]
      exact rebase_rate (h.rates k) h.sup hk _ hs x hx a zero
    intro i hi
    change i ∈ L.book.members at hi
    refine le_trans ?_ (p.const M).le
    apply Law.mono
    intro t
    by_cases he : i = k
    · subst i
      simpa only [changed,rebase,Function.update_self,hk,↓reduceIte] using hm k t
    simpa only [changed,rebase,Function.update_of_ne he,hi,↓reduceIte] using
      (h.floor i t).2.trans (hm i t)
  change 0 < p.mean ((L.rebase d e).ray k) at pos
  simp only [rebase,hk,↓reduceIte] at pos zero
  have le := p.mono z.range.2
  have hi := le.trans (outside_le C p)
  have nonneg : 0 ≤ chance G H x k a := hazard_nonneg _
  refine ⟨chance G H x k a,nonneg,?_,?_,?_⟩
  · rw [value (L.rebase d e) k _ hk,rebase_value]
    exact z.loss k hk s hs x hx a zero
  · intro i hi'
    change i ∈ L.book.members at hi'
    have ne : i ≠ k := fun he => hk (he ▸ hi')
    simp only [pay,changed,Function.update_of_ne ne,rebase,hi',hk,↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (h.test_low hm i hi' p) pos.le).trans
      (mul_le_of_le_one_left (mul_nonneg hM nonneg) hi)
  rcases nonneg.eq_or_lt with he | hp
  · obtain ⟨j,hj,hneg⟩ := h.strict s hs x hx k a (pos.trans_le le) he.symm
    refine Or.inr ⟨j,hj,?_⟩
    have ne : j ≠ k := fun eq => hk (eq ▸ hj)
    simpa only [pay,changed,rebase,Function.update_of_ne ne,hj,↓reduceIte] using hneg
  exact Or.inl hp

#print axioms high
end Link
end Scheme
end UE.Game.Nested
