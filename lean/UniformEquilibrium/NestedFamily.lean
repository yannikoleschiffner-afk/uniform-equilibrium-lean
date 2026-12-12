import UniformEquilibrium.NestedTest

/-! Continuation in a family of contact systems with the same set of
recipients. The weights and contact hazards may vary. -/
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
namespace Scheme

variable {P : Type} [TopologicalSpace P]

structure Family (L : P → Scheme I S) : Prop where
  members : ∀ p q, (L p).book.members = (L q).book.members
  rank : ∀ p q i, ((L p).book.record i).rank = ((L q).book.record i).rank
  seed : ∀ i, Continuous fun p => (L p).book.seed i
  low : ∀ i t, Continuous fun p => (L p).low i t
  high : ∀ i t, Continuous fun p => (L p).high i t
  ray : ∀ i t, Continuous fun p => (L p).ray i t
  row : ∀ i k, Continuous fun p => (L p).row i k

section
omit [Fintype I] [Fintype S]
omit [DecidableEq I] in
theorem family_const (L : Scheme I S) : Family (fun _ : P => L) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,fun _ _ => continuous_const,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const⟩

namespace Family
variable {L : P → Scheme I S} (h : Family L)
include h
omit [DecidableEq I] in
theorem comp {Y : Type} [TopologicalSpace Y] {f : Y → P} (hf : Continuous f) :
    Family (fun v => L (f v)) :=
  ⟨fun p q => h.members (f p) (f q),fun p q => h.rank (f p) (f q),
    fun i => (h.seed i).comp hf,fun i t => (h.low i t).comp hf,
    fun i t => (h.high i t).comp hf,fun i t => (h.ray i t).comp hf,fun i k => (h.row i k).comp hf⟩

theorem varies {r : P → ℝ} (hc : Continuous r) (hr : ∀ p, 0 < r p) :
    Device.Varies (fun p => (L p).game (r p) (hr p)) := by
  rcases isEmpty_or_nonempty P with emp | hne
  · exact ⟨continuous_of_discreteTopology,fun _ _ => continuous_of_discreteTopology,
      fun _ _ => continuous_of_discreteTopology,fun _ _ => continuous_of_discreteTopology,
      fun _ _ => continuous_of_discreteTopology,fun _ => continuous_of_discreteTopology⟩
  let q := Classical.choice hne
  have ext (i : I) : Continuous fun p => (L p).book.extra (r p) i := by
    have eq (p : P) := h.rank p q i
    simp only [Account.extra,eq]
    exact (hc.pow 2).pow _
  have cost (i : I) : Continuous fun p => (L p).book.weight (r p) i :=
    (h.seed i).add (ext i)
  refine ⟨hc,h.low,h.high,h.ray,?_,?_⟩
  · exact fun i k => ((h.row k i).add (ext i)).div (cost i)
      (fun p => ((L p).weight_pos (hr p) i).ne')
  intro i
  change Continuous fun p => (L p).costs (r p) i
  have eq (p : P) := h.members p q
  simp only [costs,eq]
  by_cases hi : i ∈ (L q).book.members
  · simpa only [hi,↓reduceIte] using cost i
  simp only [hi,↓reduceIte]
  exact continuous_const

theorem fixed {r : ℝ} (hr : 0 < r) :
    Device.Varies (fun p => (L p).game r hr) :=
  h.varies continuous_const (fun _ => hr)

end Family
end

variable [∀ s i, Nonempty (A s i)]

def Carries (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) (n : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, n ≤ (L.game r hr).number G C s

def Passes (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, (L.game r hr).Tested G C s

variable {L : Scheme I S} {n : ℝ}

theorem Carries.transfer {R : Scheme I S} {B : Finset S}
    (h : L.Carries G C s n)
    (eq : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r,
      (L.game r hr).number G C s = (R.game r hr).number G B s) : R.Carries G B s n := by
  filter_upwards [h,eq] with r hr he
  intro hp
  exact (hr hp).trans_eq (he hp)

theorem move {Y : Type} [MetricSpace Y] [PreconnectedSpace Y]
    {F : Y → Scheme I S} {β : Y → I → ℝ}
    (h : Family F) (ok : ∀ y, (F y).Correct D.m η (β y) C)
    (hs : s ∈ C)
    (tests : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ y, ((F y).game r hr).Tested G C s)
    (p q : Y) (hp : (F p).Carries G C s n) : (F q).Carries G C s n := by
  apply hp.transfer
  filter_upwards [tests] with r ht
  intro hr
  exact ((h.fixed hr).tracks (β := β) hs (fun y => (ok y).sound hr) (ht hr)).constant p q

#print axioms move
end Scheme
end UE.Game.Nested
