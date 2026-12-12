import UniformEquilibrium.Reduction

/-!
# One profile for all publicly observed initial states

A family of plans, indexed by initial state, can be combined into a single
behavior profile. Every unilateral deviation from the combined profile
has a matching deviation from each relevant plan with the same stream
of expected payoffs.
-/

noncomputable section
namespace UE.Game

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Histories store completed stages in reverse chronological order. -/
def initialState : History A → S → S
  | [], s => s
  | z :: h, _ => initialState h z.1

def glue (σ : S → Profile A) : Profile A :=
  fun i h s => σ (initialState h s) i h s

variable (G : Game A)

/-- Agreement on every history starting at `s` suffices for equality of streams. -/
theorem stream_eq_of_initial (ρ τ : Profile A) (s : S) (i : I)
    (agree : ∀ h u, initialState h u = s → ∀ j, ρ j h u = τ j h u) :
    G.stream s ρ i = G.stream s τ i := by
  have cmp (t) (h : History A) (u) (hu : initialState h u = s) :
      G.stage ρ i t h u = G.stage τ i t h u := by
    induction t generalizing h u with
    | zero =>
      simp only [stage, Law.mean, productLaw, agree h u hu]
    | succ n ih =>
      simp only [stage, Law.mean, productLaw, agree h u hu]
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun s' _ => congrArg (_ * ·) ?_
      exact ih _ s' (by simp [initialState, hu])
  exact funext fun t => cmp t [] s rfl

/-- The same combined profile works for any evaluation of the expected stream. -/
theorem pass_glue (σ : S → Profile A) (s : S) (v : I → ℝ) (ε : ℝ)
    (eval : (ℕ → ℝ) → ℝ) (h : G.Pass s (σ s) v ε eval) :
    G.Pass s (glue σ) v ε eval := by
  intro i
  have eq := G.stream_eq_of_initial (glue σ) (σ s) s i
    (fun h u hu j => by simp [glue, hu])
  rw [eq]
  refine ⟨(h i).1, ?_⟩
  intro τ hd
  let ρ := Function.update (σ s) i (τ i)
  have dev : Deviation (σ s) ρ i := fun j ne => Function.update_of_ne ne _ _
  have agrees : ∀ h u, initialState h u = s → ∀ j, τ j h u = ρ j h u := by
    intro h u hu j
    by_cases ne : j = i
    · subst j
      simp [ρ]
    rw [hd j ne, dev j ne]
    simp [glue, hu]
  rw [G.stream_eq_of_initial τ ρ s i agrees]
  exact (h i).2 ρ dev

/-- Equivalent formulation of `Uniform` with a single history-dependent profile. -/
theorem onePlan : G.Uniform ↔ ∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s, (∀ n ≥ N, G.Pass s σ (v s) ε (fun u => avg u n)) ∧
           (∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s σ (v s) ε (fun u => disc u q)) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun ε he => ?_⟩
    obtain ⟨σ, N, q₀, pn, pq, uq, h⟩ := hv ε he
    exact ⟨glue σ, N, q₀, pn, pq, uq, fun s =>
      ⟨fun n hn => G.pass_glue σ s _ _ _ ((h s).1 n hn),
       fun q hq ql => G.pass_glue σ s _ _ _ ((h s).2 q hq ql)⟩⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun ε he => ?_⟩
    obtain ⟨σ, N, q₀, pn, pq, uq, h⟩ := hv ε he
    exact ⟨fun _ => σ, N, q₀, pn, pq, uq, h⟩

#print axioms onePlan
end UE.Game
