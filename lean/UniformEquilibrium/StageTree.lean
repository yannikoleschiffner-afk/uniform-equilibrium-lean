import UniformEquilibrium.Cap
import UniformEquilibrium.Detection

/-! Composition of a public test through a simultaneous stage and its
random successor. The selector can be chosen after the entire tree is built. -/

noncomputable section
namespace UE
open Finset Detection Discounted
open scoped Classical

namespace Detection.Tree
variable {I X : Type} [DecidableEq I] [Fintype X]

def loss (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) : ℝ :=
  T.expect i ν (fun xs => if T.event xs = true ∧ b xs ≠ i then 1 else 0)

theorem loss_nonneg (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) :
    0 ≤ T.loss b i ν := by
  refine (T.expect_const i ν 0).symm.le.trans (T.expect_mono i ν ?_)
  intro xs _
  split <;> norm_num

end Detection.Tree

namespace Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Symbol := S ⊕ (Σ s, Σ i, A s i)
abbrev Test := Tree I (Symbol A)
abbrev Judge := List (Symbol A) → I
abbrev Sampling := List (Symbol A) → Law (Symbol A)

variable {A} (G : Game A) {s : S}

def forecast (x : Mix A s) (f : Joint A s → S → ℝ) : ℝ :=
  (joint x).mean fun a => (G.move s a).mean (f a)

omit [Fintype S] in
theorem reveal_joint (x : Mix A s) (f : Joint A s → ℝ)
    (js : List I) (hn : js.Nodup) (hall : ∀ j, j ∈ js) (a : Joint A s) :
    reveal x f js a = (joint x).mean f := by
  have hu : js.toFinset = univ := by ext j; simp [hall]
  rw [reveal_partial _ _ js hn]
  simp [hall, hu, Law.mean, joint]

variable [∀ t i, Nonempty (A t i)]

/-- The probability and the loss under *any* continuation resampling law
are both propagated by conditional expectation. Only the deviating player's
first marginal is changed. -/
theorem stage_tree (x : Mix A s) (T : Joint A s → S → Test A) :
    ∃ R : Test A, R.prob = G.forecast x (fun a t => (T a t).prob) ∧
      ∀ b : Judge A, ∃ c : Joint A s → S → Judge A,
        ∀ (i : I) (y : Mix A s), (∀ j, j ≠ i → y j = x j) →
        ∀ ν : Joint A s → S → Sampling A, ∃ μ : Sampling A,
          R.loss b i μ = G.forecast y (fun a t => (T a t).loss (c a t) i (ν a t)) := by
  let emit : ∀ j, A s j → Symbol A := fun j d => .inr ⟨s,j,d⟩
  let read := fun j => Function.invFun (emit j)
  have he (j) (d) : read j (emit j d) = d := by
    apply Function.leftInverse_invFun
    exact Sum.inr_injective.comp (sigma_mk_injective.comp sigma_mk_injective)
  let send : S → Symbol A := Sum.inl
  let back : Symbol A → S := Sum.elim id (fun _ => s)
  have hs (t) : back (send t) = t := rfl
  let U : Joint A s → Test A :=
    fun a => .node none (Tree.encode send (G.move s a)) (fun z => T a (back z))
  let js : List I := univ.toList
  have hn : js.Nodup := nodup_toList _
  have hall (j : I) : j ∈ js := by simp [js]
  let a₀ : Joint A s := fun j => Classical.ofNonempty
  have hagree (d : Joint A s) (j : I) (hj : j ∉ js) : a₀ j = d j := (hj (hall j)).elim
  refine ⟨Tree.block emit read x U js a₀, ?_, ?_⟩
  · rw [Tree.block_prob emit read he, reveal_joint x _ _ hn hall]
    simp only [U, Tree.prob, Tree.encode_mean, hs, forecast]
  intro b
  refine ⟨fun a t xs => b (js.map (fun j => emit j (a j)) ++ send t :: xs), ?_⟩
  intro i y hy ν
  let future : Joint A s → Sampling A := fun a xs =>
    match xs with
    | [] => Tree.encode send (G.move s a)
    | z :: zs => ν a (back z) zs
  refine ⟨Tree.blockPlan emit read y future js a₀, ?_⟩
  unfold Tree.loss
  rw [Tree.block_expect emit read he _ _ _ hy _ _ _ hn, reveal_joint y _ _ hn hall]
  simp only [Tree.block_event emit read he _ _ js a₀ _ (hagree _)]
  simp only [U, Tree.expect, Tree.draw, reduceCtorEq, ↓reduceIte,
    Tree.encode_mean, future, Tree.event, hs, forecast]

#print axioms stage_tree
end Game
end UE
