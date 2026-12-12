import UniformEquilibrium.NestedContract

/-! Activation of a coordinate. The scope of the contact is the class
immediately before the cut. This includes activation without a cut. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

def delta (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (k : I) (t : S) :=
  m t k - η - α k

def initialScore (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) (k : I) (t : S) :=
  if t ∈ C then 0 else delta m η α k t

def add (L : Scheme I S) (C : Finset S) (k : I) (l : S → ℝ) : Scheme I S :=
  { L.replace k l with book := L.book.extend k C (L.high k) l }

structure Cut (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (C B : Finset S) (g : ℝ) (k : I) : Prop
    extends Ready L G m η α C g where
  free : k ∉ L.book.members
  scope : L.ray k ≤ outside C
  sub : B ⊆ C
  keep : ∀ t ∈ C, t ∈ B ↔ m t k = α k + η

def stage (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) (k : I)
    (z : Segment) := segment (initialScore m η α C k) (delta m η α k) z

variable {v : Segment}
namespace Cut
variable (h : L.Cut G m η α C B g k)
include h

theorem floor_le (t : S) (ht : t ∈ C) : m t k ≤ α k + η :=
  sub_nonpos.mp ((h.floor k t).1.trans_eq (h.vanish k t ht).1)

theorem negative (t : S) (ht : t ∈ C) (hn : t ∉ B) : delta m η α k t < 0 := by
  have he := (h.floor_le t ht).lt_of_ne (fun e => hn ((h.keep t ht).mpr e))
  unfold delta
  linarith

theorem endpoint (t : S) :
    m t k - (α k + η) ≤ initialScore m η α C k t ∧ initialScore m η α C k t ≤ L.high k t := by
  by_cases ht : t ∈ C
  · rw [initialScore,ite_eq_left ht,(h.vanish k t ht).2.1]
    exact ⟨sub_nonpos.mpr (h.floor_le t ht),le_rfl⟩
  rw [initialScore,ite_eq_right ht,delta]
  constructor <;> linarith only [(h.floor k t).1,(h.floor k t).2]

theorem bound (z : Segment) (t : S) :
    m t k - (α k + η) ≤ stage m η α C k z t ∧ stage m η α C k z t ≤ L.high k t := by
  have he : delta m η α k t = m t k - (α k + η) := by unfold delta; ring
  exact ⟨le_interp z.property (h.endpoint t).1 he.ge,
    interp_le z.property (h.endpoint t).2 (he.le.trans ((h.floor k t).1.trans (h.floor k t).2))⟩

theorem correct (z : Segment) : (L.add C k (stage m η α C k z)).Correct m η α B := by
  let l := stage m η α C k z
  have inside (t : S) (ht : t ∈ B) : l t = 0 := by
    have e : delta m η α k t = 0 := by
      unfold delta
      linarith only [(h.keep t (h.sub ht)).mp ht]
    simp only [l,stage,segment,initialScore,h.sub ht,↓reduceIte,e,interp_self]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi t ht
    rcases mem_insert.mp hi with rfl | hi
    · exact (h.keep t (h.sub ht)).mp ht
    exact h.tight i hi t (h.sub ht)
  · intro i t ht
    refine ⟨?_,(h.vanish i t (h.sub ht)).2⟩
    change Function.update L.low k l i t = _
    by_cases he : i = k
    · subst i
      rw [Function.update_self,inside t ht]
    rw [Function.update_of_ne he,(h.vanish i t (h.sub ht)).1]
  · intro i t
    refine ⟨(h.ray i t).1, (h.ray i t).2.trans ?_⟩
    by_cases ht : t ∈ B
    · simp [outside,ht,h.sub ht]
    simp only [outside,ht,↓reduceIte]
    split <;> norm_num
  · intro i t
    by_cases he : i = k
    · subst i
      simpa only [add,replace,Function.update_self] using h.bound z t
    simpa only [add,replace,Function.update_of_ne he] using h.floor i t
  intro i hi t
  by_cases he : i = k
  · subst i
    simp only [add,replace,Account.extend,Function.update_self,le_refl,true_and]
    exact h.scope t
  simpa only [add,replace,Account.extend,Function.update_of_ne he] using
    h.limits i ((mem_insert.mp hi).resolve_left he) t

theorem new_rates (l : S → ℝ) : (L.add C k l).Rates G m η α B g :=
  fun i => (h.rates.replace h.sup h.free l i).mono h.sub le_rfl

theorem support (l : S → ℝ) : (L.add C k l).Supported :=
  fun i hi => h.sup i (fun hv => hi (mem_insert_of_mem hv))

theorem prepare : (L.replace k (initialScore m η α C k)).Ready G m η α C g :=
  h.toReady.replace h.free (fun _ ht => ite_eq_left ht) h.endpoint

omit h in
theorem prepared [∀ s i, Nonempty (A s i)] (h : L.Cut G D.m η α C B g k)
    (hs : s ∈ B) (carry : L.Carries G C s n) :
    (L.replace k (initialScore D.m η α C k)).Carries G C s n :=
  h.toReady.prepare h.free (fun _ ht => ite_eq_left ht) h.endpoint (h.sub hs) carry

theorem ratio (hr : 0 < r) (l : S → ℝ) :
    ((L.replace k l).game r hr).ratio = ((L.add C k l).game r hr).ratio := by
  funext i j
  by_cases hi : i = k
  · subst i
    have hm := h.sup.inactive h.free
    simp only [game,price,replace,add,Account.extend,Account.weight,h.sup k h.free j,hm,zero_add]
    have hn := L.book.extra_pos hr k
    have hn' := (L.book.extend k C (L.high k) l).extra_pos hr k
    exact (div_self hn.ne').trans (div_self hn'.ne').symm
  simp only [game,price,replace,add,Account.extend,Account.weight,Account.extra,
    Function.update_of_ne hi]

#print axioms correct
end Cut
end Scheme
end UE.Game.Nested
