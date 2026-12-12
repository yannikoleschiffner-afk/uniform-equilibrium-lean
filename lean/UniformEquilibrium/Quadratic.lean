import UniformEquilibrium.CostRecursion

/-! Quadratic gain for a public lottery with a known vector of means. -/
noncomputable section
namespace UE.Game
open Finset Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem forecast_sum {J : Type} (x : Mix A s) (D : Finset J) (f : J → Joint A s → S → ℝ) :
    G.forecast x (fun a t => ∑ j ∈ D, f j a t) =
      ∑ j ∈ D, G.forecast x (f j) := by
  unfold forecast
  rw [Law.sum _ D (fun j a => (G.move s a).mean (f j a))]
  simp only [Law.sum _ D (fun j => f j _)]

def killed (t : S) : ℝ := if G.Statewise t then 1 else 0
def sq (u : I → ℝ) : ℝ := ∑ i, u i ^ 2
def tilt (p u : I → ℝ) : ℝ := ∑ i, p i * u i
def quad (c : ℝ) (p u : I → ℝ) : ℝ := c * sq u + tilt p u

variable {G}
theorem Feasible.variance {m : S → I → ℝ} {η : ℝ} {x : Mix A s}
    {W : Joint A s → S → I → ℝ} {Y : I → ℝ} (h : G.Feasible m η x W Y)
    (c : ℝ) (p : I → ℝ) :
    G.forecast x (fun a t => quad c p (W a t)) =
      quad c p Y + c * G.forecast x (fun a t => sq (W a t - Y)) := by
  have eq (a : Joint A s) (t : S) :
      quad c p (W a t) = quad c p Y + c * sq (W a t - Y) +
      (∑ i, (2 * c * Y i + p i) * (W a t i - Y i)) := by
    simp only [quad, sq, tilt, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [eq]
  rw [forecast_add, forecast_add, forecast_const, forecast_mul,
    forecast_sum _ _ _ (fun i a t => (2 * c * Y i + p i) * (W a t i - Y i))]
  simp only [forecast_mul, forecast_sub, forecast_const, h.mean, sub_self, mul_zero,
    sum_const_zero, add_zero]

omit [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] in
theorem quad_lower {c : ℝ} (hc : 0 < c) {p : I → ℝ} (hp : ∀ i, |p i| ≤ c) (u : I → ℝ) :
    -(Fintype.card I : ℝ) * c ≤ quad c p u := by
  simp only [quad, sq, tilt, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _i : I, -c := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hu : |u i| ≤ (u i)^2 + 1 := by
        nlinarith [sq_nonneg (|u i| - 1), sq_abs (u i), abs_nonneg (u i)]
      have he := (neg_le_abs (p i * u i)).trans ((abs_mul _ _).le.trans
        (mul_le_mul (hp i) hu (abs_nonneg _) hc.le))
      linarith

omit [DecidableEq I] [Fintype S] [∀ s i, Fintype (A s i)] in
theorem quad_upper {c B : ℝ} (hc : 0 < c) {p u : I → ℝ} (hp : ∀ i, |p i| ≤ c)
    (hu : ∀ i, |u i| ≤ B) :
    quad c p u ≤ Fintype.card I * (c * (B^2 + B)) := by
  simp only [quad, sq, tilt, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _i : I, c * (B^2 + B) := by
      apply sum_le_sum
      intro i _
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hc.le) ?_
      · nlinarith [sq_abs (u i), abs_nonneg (u i), hu i]
      · exact (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul (hp i) (hu i) (abs_nonneg _) hc.le))
    _ = _ := by simp

theorem Label.solved_bound {m : S → I → ℝ} {η : ℝ} {u : I → ℝ}
    (hu : G.Label m η s u) (hs : G.Statewise s) (i : I) : |u i| ≤ G.B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨σ, N, pn, ok⟩ := hu.1 hs ε hε
  obtain ⟨hl, hh⟩ := ok N le_rfl i
  obtain ⟨hb, ht⟩ := abs_le.mp (avg_bound (G.stream_bound s σ i) pn)
  exact abs_le.mpr ⟨by linarith [hh σ (fun _ _ => rfl)], by linarith⟩

end UE.Game
