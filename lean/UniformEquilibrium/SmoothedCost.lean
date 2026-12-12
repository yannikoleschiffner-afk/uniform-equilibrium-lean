import UniformEquilibrium.AnalyticImports
import UniformEquilibrium.CostRecursion
open MeasureTheory Finset
open scoped ContDiff

/-! Smoothing with a common nonnegative kernel preserves the one-stage
inequality, even if some of the successors have already been solved. -/
noncomputable section
namespace UE

namespace Law
variable {T X : Type} [Fintype T] [MeasurableSpace X] {μ : Measure X}
variable (p : Law T) {f : T → X → ℝ}

theorem integrable_mean (hf : ∀ t, Integrable (f t) μ) :
    Integrable (fun z => p.mean fun t => f t z) μ :=
  integrable_finsetSum univ (f := fun t z => p.mass t * f t z)
    (fun t _ => (hf t).const_mul _)

theorem integral_mean (hf : ∀ t, Integrable (f t) μ) :
    (∫ z, p.mean (fun t => f t z) ∂μ) = p.mean (fun t => ∫ z, f t z ∂μ) := by
  unfold mean
  rw [integral_finsetSum _ (f := fun t z => p.mass t * f t z)
    (fun t _ => (hf t).const_mul _)]
  simp only [integral_const_mul]
end Law

namespace Game
open Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem integral_comparison {X : Type} [MeasurableSpace X] {μ : Measure X}
    (x : Mix A s) {f : X → ℝ} {g : Joint A s → S → X → ℝ}
    (hf : Integrable f μ) (hg : ∀ a t, Integrable (g a t) μ)
    (h : ∀ z, f z ≤ G.forecast x (fun a t => g a t z)) :
    (∫ z, f z ∂μ) ≤ G.forecast x (fun a t => ∫ z, g a t z ∂μ) := by
  let k := fun a z => (G.move s a).mean (fun t => g a t z)
  have hk (a) : Integrable (k a) μ := Law.integrable_mean _ (hg a)
  have he := integral_mono hf ((joint x).integrable_mean hk) h
  rw [Law.integral_mean _ hk] at he
  simpa only [k, Law.integral_mean _ (hg _), forecast] using he

variable [∀ t i, Nonempty (A t i)]

/-- A common smooth positive subsolution at all unresolved states, before
the quadratic correction. -/
theorem smooth_cost {m : S → I → ℝ} (cap : G.Cap m) {η b : ℝ} (hη : 0 < η) (ltη : η ≤ 1)
    (hgap : ∀ t, ¬ G.Statewise t → ∀ u, b ≤ G.cost η t u) :
    ∃ U : S → (I → ℝ) → ℝ, (∀ t, ContDiff ℝ ∞ (U t)) ∧
      (∀ t, ¬ G.Statewise t → ∀ u, b ≤ U t u) ∧
      ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
        U s Y ≤ G.forecast x (fun a t => G.live U t (W a t)) := by
  let φ : ContDiffBump (0 : I → ℝ) := ⟨η/2, η, half_pos hη, half_lt_self hη⟩
  let ψ := φ.normed volume
  let U := fun t => convolution ψ (G.cost η t) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let f := fun t u z => ψ z * G.cost η t (u - z)
  have eq (t u) : U t u = ∫ z, f t u z := by
    simp only [U, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, f]
  have hc (t) := (G.cost_lipschitz η t).continuous
  have hint (t u) : Integrable (f t u) volume :=
    (φ.continuous_normed.mul ((hc t).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
  refine ⟨U, fun t => φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed (hc t).locallyIntegrable, ?_, ?_⟩
  · intro t ht u
    calc
      b = ∫ z, ψ z * b := by rw [integral_mul_const, φ.integral_normed, one_mul]
      _ ≤ U t u := by
        rw [eq]
        exact integral_mono (φ.integrable_normed.mul_const _) (hint t u)
          (fun z => mul_le_mul_of_nonneg_left (hgap t ht _) (φ.nonneg_normed z))
  intro t x W Y ok
  let g := fun a v z => ψ z * G.live (G.cost η) v (W a v - z)
  have hg (a v) : Integrable (g a v) volume := by
    by_cases h : G.Statewise v
    · simp [g, live, h]
    simpa only [g, live, h, ↓reduceIte] using hint v (W a v)
  have eg (a v) : G.live U v (W a v) = ∫ z, g a v z := by
    by_cases h : G.Statewise v
    · simp [g, live, h]
    simpa only [g, live, h, ↓reduceIte] using eq v (W a v)
  simp only [eg, eq]
  apply G.integral_comparison x (hint _ _) hg
  intro z
  dsimp only [g, f]
  rw [forecast_mul]
  by_cases hz : ψ z = 0
  · simp [hz]
  have hs : z ∈ Function.support ψ := hz
  rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hs
  have hz' (i : I) : |(-z) i| ≤ η := by
    rw [Pi.neg_apply, abs_neg, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm z i).trans hs.le
  have sub := ok.shifted_cost cap hη.le ltη hz'
  simp only [← sub_eq_add_neg] at sub
  exact mul_le_mul_of_nonneg_left sub (φ.nonneg_normed z)

#print axioms smooth_cost
end Game
end UE
