import UniformEquilibrium.Continuation

noncomputable section
namespace UE.Game
open Filter
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A separate punishment profile may be chosen at each public state and
for each identified player. The horizon cutoff is independent of the deviation. -/
def Cap (G : Game A) (m : S → I → ℝ) : Prop :=
  ∀ (s : S) (i : I) (e : ℝ), 0 < e → ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop,
    ∀ τ, Deviation σ τ i → avg (G.stream s τ i) n ≤ m s i + e

def Floor (G : Game A) (m : S → I → ℝ) : Prop :=
  ∀ (s : S) (i : I) (e : ℝ), 0 < e → ∀ σ : Profile A, ∃ τ, Deviation σ τ i ∧
    ∀ᶠ n : ℕ in atTop, m s i - e ≤ avg (G.stream s τ i) n

theorem Floor.le_target {G : Game A} {m : S → I → ℝ} (h : G.Floor m)
    {s : S} {v : I → ℝ} (hv : ∀ e : ℝ, 0 < e → G.Anchor s v e) (i : I) :
    m s i ≤ v i := by
  by_contra! hgt
  let e := (m s i - v i) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨σ, N, _, hσ⟩ := hv e he
  obtain ⟨τ, hd, hτ⟩ := h s i e he σ
  obtain ⟨n, hn, hl⟩ := ((eventually_ge_atTop N).and hτ).exists
  have hu := (hσ n hn i).2 τ hd
  dsimp [e] at hl hu
  linarith

end UE.Game
