import UniformEquilibrium.NestedForced
import UniformEquilibrium.NestedDebit

/-! A system of fixed contacts determines the auxiliary game at each
positive cutoff. Inactive recipients have weight zero in the test. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

structure Scheme (I S : Type) where
  book : Account I S
  low : I → S → ℝ
  high : I → S → ℝ
  ray : I → S → ℝ
  row : I → I → ℝ
  seed_nonneg : ∀ i, 0 ≤ book.seed i
  row_nonneg : ∀ k i, 0 ≤ row k i
  diagonal : ∀ i, row i i = book.seed i

namespace Scheme
variable (L : Scheme I S)

def costs (r : ℝ) (i : I) := if i ∈ L.book.members then L.book.weight r i else 0
def price (r : ℝ) (k i : I) := L.row k i + L.book.extra r i

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem weight_pos (hr : 0 < r) (i : I) : 0 < L.book.weight r i :=
  add_pos_of_nonneg_of_pos (L.seed_nonneg i) (L.book.extra_pos hr i)

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem price_pos (hr : 0 < r) (k i : I) : 0 < L.price r k i :=
  add_pos_of_nonneg_of_pos (L.row_nonneg k i) (L.book.extra_pos hr i)

def game (r : ℝ) (hr : 0 < r) : Device I S where
  r := r
  pos := hr
  low := L.low
  high := L.high
  ray := L.ray
  ratio i k := L.price r k i / L.book.weight r i
  positive i k := div_pos (L.price_pos hr k i) (L.weight_pos hr i)
  diag i := by
    have h : L.price r i i = L.book.weight r i := by rw [price,L.diagonal]; rfl
    rw [h,div_self (L.weight_pos hr i).ne']
  w := L.costs r

structure Correct (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) : Prop where
  tight : ∀ i ∈ L.book.members, ∀ t ∈ C, m t i = α i + η
  vanish : ∀ i, ∀ t ∈ C, L.low i t = 0 ∧ L.high i t = 0 ∧ L.ray i t = 0
  ray : ∀ i t, outside L.book.root t ≤ L.ray i t ∧ L.ray i t ≤ outside C t
  floor : ∀ i t, m t i - (α i + η) ≤ L.low i t ∧ L.low i t ≤ L.high i t
  limits : ∀ i ∈ L.book.members, ∀ t, L.high i t ≤ (L.book.record i).high t ∧
    L.low i t ≤ (L.book.record i).low t ∧ L.ray i t ≤ outside (L.book.record i).scope t

variable {L}
omit [Fintype I] [Fintype S] in
theorem Correct.sound (h : L.Correct m η α C) (hr : 0 < r) :
    (L.game r hr).Sound m η α C := by
  refine ⟨?_,?_,h.vanish,fun i t => (h.ray i t).2,fun i t =>
    ⟨(h.floor i t).1,(h.floor i t).1.trans (h.floor i t).2⟩⟩
  · intro i
    change 0 ≤ L.costs r i
    unfold costs
    split
    · exact (L.weight_pos hr i).le
    exact le_rfl
  intro i hi
  exact h.tight i (by_contra fun hn => hi (ite_eq_right hn))

omit [Fintype I] [DecidableEq I] in
theorem Correct.base (h : L.Correct m η α C) (r : ℝ) (i : I) (hi : i ∈ L.book.members)
    (p : Law S) : (L.book.record i).Allows p r (p.mean (L.low i)) :=
  ⟨p.mono (fun t => (h.floor i t).2.trans (h.limits i hi t).1),
    fun _ => p.mono (fun t => (h.limits i hi t).2.1)⟩

theorem Correct.allows (h : L.Correct m η α C) (hr : 0 < r)
    (G : Game A) (x : Mix A s) (k : I) (d : A s k) :
    L.book.Allows (G.response x k d) r
      (fun i => (G.response x k d).mean ((L.game r hr).switchInc G x k d i)) := by
  intro i hi
  by_cases he : i = k
  · subst i
    simp only [Device.switchInc,Function.update_self]
    constructor
    · refine Law.mono _ fun t => ?_
      exact (interp_le (ramp_mem _ _) (h.floor k t).2 le_rfl).trans (h.limits k hi t).1
    intro low
    have lt : (L.game r hr).risk G x k d ≤ r/2 :=
      ((G.response x k d).mono (fun t => (h.limits k hi t).2.2)).trans low
    refine Law.mono _ fun t => ?_
    change interp (ramp (r/2) _) (L.low k t) (L.high k t) ≤ _
    rw [ramp_zero (half_pos hr) lt,interp_zero]
    exact (h.limits k hi t).2.1
  simp only [Device.switchInc,Function.update_of_ne he]
  exact h.base r i hi _

omit [Fintype S] in
theorem costs_sum (L : Scheme I S) (r : ℝ) (f : I → ℝ) :
    ∑ i, L.costs r i * f i = L.book.total r f := by
  rw [Account.total,← sum_subset (subset_univ L.book.members)
    (f := fun i => L.costs r i * f i) (fun i _ hi => by simp [costs,hi])]
  exact sum_congr rfl fun i hi => by simp [costs,hi]

omit [Fintype S] in
theorem factor_sum (L : Scheme I S) (hr : 0 < r) (k : I) (e : ℝ) (f : I → ℝ) :
    ∑ i, L.costs r i * interp e 1 ((L.game r hr).ratio i k) * f i =
    interp e (L.book.total r f) (∑ i ∈ L.book.members, L.price r k i * f i) := by
  rw [← sum_subset (subset_univ L.book.members)
    (f := fun i => L.costs r i * interp e 1 ((L.game r hr).ratio i k) * f i)
    (fun i _ hi => by simp [costs,hi])]
  simp only [Account.total,interp,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [costs,ite_eq_left hi]
  change L.book.weight r i * ((1-e)*1 + e*(L.price r k i / L.book.weight r i)) * f i = _
  have hn := (L.weight_pos hr i).ne'
  field_simp

#print axioms Correct.allows
#print axioms factor_sum
end Scheme
end UE.Game.Nested
