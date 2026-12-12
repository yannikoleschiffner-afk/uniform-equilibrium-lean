import UniformEquilibrium.SmoothedCost
import UniformEquilibrium.Quadratic

/-!
The potential principle. The coefficient of the common linear perturbation
can still be chosen in a full neighborhood of zero. It cancels in the
expectation except for transitions to solved states.
-/
noncomputable section
namespace UE.Game
open Finset Discounted
open scoped Classical ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

structure Potential (m : S → I → ℝ) (η c : ℝ) (V : S → (I → ℝ) → ℝ) : Prop where
  positive : 0 < c
  smooth : ∀ t, ContDiff ℝ ∞ (V t)
  pos : ∀ t, ¬ G.Statewise t → ∀ u, 0 < V t u
  drop : ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
    V s Y + c * G.forecast x (fun a t => G.killed t + sq (W a t - Y)) ≤
      G.forecast x (fun a t => G.live V t (W a t))

omit [DecidableEq I] [∀ s i, Fintype (A s i)] in
private theorem choose_margin {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ Fintype.card I * c < b / 2 ∧
      c + Fintype.card I * (c * (G.B^2 + G.B)) ≤ b / 2 := by
  let K := 1 + (Fintype.card I : ℝ) * (G.B^2 + G.B + 1)
  have hB := G.nonneg
  have Kpos : 0 < K := by unfold K; positivity
  let c := (b / 2) / K
  have hc : 0 < c := by unfold c; positivity
  have eq : c * (1 + (Fintype.card I : ℝ) * (G.B^2 + G.B + 1)) = b / 2 :=
    div_mul_cancel₀ _ Kpos.ne'
  have pp : 0 ≤ (Fintype.card I : ℝ) * (c * (G.B^2 + G.B)) := by positivity
  have pp' : 0 ≤ (Fintype.card I : ℝ) * c := by positivity
  exact ⟨c, hc, by linarith only [eq, hc, pp], by linarith only [eq, pp']⟩

private theorem correct {m : S → I → ℝ} {η b c : ℝ}
    (hc : 0 < c) (hl : Fintype.card I * c < b / 2)
    (hu : c + Fintype.card I * (c * (G.B^2 + G.B)) ≤ b / 2)
    {U : S → (I → ℝ) → ℝ} (hU : ∀ t, ContDiff ℝ ∞ (U t))
    (hgap : ∀ t, ¬ G.Statewise t → ∀ u, b ≤ U t u)
    (hsub : ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
      U s Y ≤ G.forecast x (fun a t => G.live U t (W a t)))
    (p : I → ℝ) (hp : ∀ i, |p i| ≤ c) :
    G.Potential m η c (fun t u => U t u - b / 2 + c * sq u + tilt p u) := by
  let V := fun t u => U t u - b / 2 + c * sq u + tilt p u
  have eq (t u) : V t u = U t u - b/2 + quad c p u := by unfold V quad; ring
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro t
    unfold sq tilt
    have hu' := hU t
    fun_prop
  · intro t ht u
    change 0 < V t u
    rw [eq]
    linarith only [hgap t ht u, quad_lower hc hp u, hl]
  intro s x W Y h
  change V s Y + c * _ ≤ G.forecast x (fun a t => G.live V t (W a t))
  have comp : G.forecast x (fun a t => G.live U t (W a t) - b/2 +
      quad c p (W a t) + c * G.killed t) ≤
      G.forecast x (fun a t => G.live V t (W a t)) := by
    refine G.forecast_mono x ?_
    intro a ha t
    by_cases ht : G.Statewise t
    · simp only [live, killed, ht, ↓reduceIte]
      linarith only [hu, quad_upper hc hp ((h.label a ha t).solved_bound ht)]
    simp only [live, killed, ht, ↓reduceIte, eq, mul_zero, add_zero, le_refl]
  rw [forecast_add, forecast_add, forecast_sub, forecast_const, h.variance, forecast_mul] at comp
  rw [eq, forecast_add]
  linarith only [comp, hsub s x W Y h]

variable [Nonempty I] [∀ t i, Nonempty (A t i)]

/-- A common positive margin and a whole family of perturbations, for
every sufficiently small positive slack. -/
theorem potentials {m : S → I → ℝ} (cap : G.Cap m) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ ∀ η, 0 < η → η ≤ δ →
      ∃ U : S → (I → ℝ) → ℝ, (∀ t, ContDiff ℝ ∞ (U t)) ∧
      ∀ p : I → ℝ, (∀ i, |p i| ≤ c) →
        G.Potential m η c (fun t u => U t u + tilt p u) := by
  obtain ⟨δ, pd, ld, gap⟩ := G.cost_gap
  obtain ⟨c, pc, cl, cu⟩ := G.choose_margin (pow_pos pd 2)
  refine ⟨δ, c, pd, ld, pc, fun η pe le => ?_⟩
  obtain ⟨U, hU, bg, sub⟩ := G.smooth_cost cap pe (le.trans ld.le)
    (fun t ht => gap t ht η le)
  refine ⟨fun t u => U t u - δ^2 / 2 + c * sq u, ?_, G.correct pc cl cu hU bg sub⟩
  intro t
  have h := hU t
  unfold sq
  fun_prop

#print axioms potentials
end UE.Game
