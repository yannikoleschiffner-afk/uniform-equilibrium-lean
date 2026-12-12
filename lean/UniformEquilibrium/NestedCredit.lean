import UniformEquilibrium.NestedShift

/-! A site can be chosen independently at each level. -/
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


def Credit (P : File I S) (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (v : S → ℝ) :=
  ∃ y, Sites D η V b U α C P.plan y ∧
    ∀ s ∈ C, ∀ t ∈ C, (P.shift (V s) (α,y)).Carries G C t (v t)

theorem Present.sites (h : P.Present D η V b U α C v g) :
    Sites D η V b U α C P.plan
      (fun i => if i ∈ P.plan.book.members then 0 else P.pt i) := by
  refine ⟨?_,?_,?_,?_,?_,fun i hi => ite_eq_left hi⟩
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.point i hi
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.facing i hi
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.height i hi
  · intro i hi
    simp only [hi,↓reduceIte,h.owner]
  intro k hk i hi t ht
  simp only [hk,↓reduceIte,← h.row k hk t ht,h.ready.sup i hi k]

theorem Present.credit (h : P.Present D η V b U α C v g) :
    P.Credit D η V b U α C v := by
  refine ⟨_,h.sites,?_⟩
  intro s hs t ht
  have he (i : I) : excess (P.scope i) α (P.label i) i = P.plan.high i := by
    funext j
    rw [h.high]; rfl
  have hl : (fun i => if i ∈ P.plan.book.members then P.plan.low i else P.plan.high i) =
      P.plan.low := by
    funext i
    by_cases hi : i ∈ P.plan.book.members <;> simp [hi,h.free]
  let y (i : I) := if i ∈ P.plan.book.members then 0 else P.pt i
  have hr : (fun i => if i ∈ P.plan.book.members then P.plan.row i
      else weights (V s) (y i) i P.plan.book.seed) = P.plan.row := by
    funext i
    by_cases hi : i ∈ P.plan.book.members
    · simp [hi]
    simp [hi,y,← h.row i hi s hs]
  have eq : P.shift (V s) (α,y) = P.plan := by
    simp only [shift,he,hl,hr]
  change (P.shift (V s) (α,y)).Carries G C t (v t)
  rw [eq]
  exact h.carry t ht

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (cred : P.Credit D η V b U α C v) (hy : Sites D η V b U α C P.plan y)
include h cred

include hy in
theorem any_site (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) :
    (P.shift (V s) (α,y)).Carries G C t (v t) := by
  obtain ⟨z,hz,hc⟩ := cred
  exact Scheme.same_rows (h.ok hs hz) (h.ok hs hy) rfl rfl rfl rfl ht (hc s hs t ht)

theorem realize : ∃ Q : File I S, Q.Present D η V b U α C v g ∧
    Q.plan.book = P.plan.book := by
  obtain ⟨s,hs⟩ := h.ne
  obtain ⟨y,hy,car⟩ := cred
  let Q : File I S := ⟨P.shift (V s) (α,y),P.scope,P.label,
    fun i => if i ∈ P.plan.book.members then P.pt i else y i⟩
  have eq (i : I) (hi : i ∉ P.plan.book.members) : Q.pt i = y i := ite_eq_right hi
  have st : Q.State D η U α C v g := by
    refine ⟨h.ne,h.root,h.ok hs hy,car s hs,h.sub,h.unsolved,h.inputs,h.ext,h.current,
      ?_,?_,?_,h.ray,fun _ _ => rfl,h.keep_low,?_⟩
    · intro i hi t ht
      change i ∈ P.plan.book.members at hi
      simpa only [Q,hi,↓reduceIte] using h.frozen i hi t ht
    · intro i
      by_cases hi : i ∈ P.plan.book.members
      · simp only [Q,hi,↓reduceIte,h.owner,h.fixed i hi]
      rw [eq i hi,hy.owner i hi]
    · intro i
      by_cases hi : i ∈ P.plan.book.members
      · simpa only [Q,hi,↓reduceIte] using h.le.trans (h.above i)
      rw [eq i hi]
      exact (h.minima s hs).lower _ (hy.point i hi s hs)
    intro i hi
    exact ite_eq_right hi
  refine ⟨Q,⟨st,?_,h.reg.unsolved,h.minima,h.common,h.comm⟩,rfl⟩
  constructor
  · intro i hi
    rw [eq i hi]
    exact hy.point i hi
  · intro i hi
    rw [eq i hi]
    exact hy.facing i hi
  · intro i hi t ht
    rw [eq i hi]
    exact hy.height i hi t ht
  intro i hi t ht
  rw [eq i hi]
  exact (h.owner' hs hy i hi).row t ht

#print axioms realize
end Position
end File
end UE.Game.Nested
