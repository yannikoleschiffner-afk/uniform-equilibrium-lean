import UniformEquilibrium.NestedBirthIndex

/-! One admissible input bounds all admissible inputs near the initial one
from above. It can be chosen inside any given neighborhood. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v y : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

/-- Truncating a small positive shift gives a common upper bound for
all nearby admissible inputs, even at a ceiling or solved state. -/
theorem envelope (hu : D.Inputs η u) {P : (S → I → ℝ) → Prop}
    (h : ∀ᶠ y in 𝓝 u, P y) :
    ∃ y, D.Inputs η y ∧ P y ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v → v ≤ y := by
  let f (δ : ℝ) (t : S) (i : I) :=
    if G.Statewise t then D.v t i else min (G.B+1) (u t i + δ)
  have hc : Continuous f := by
    refine continuous_pi fun t => continuous_pi fun i => ?_
    by_cases ht : G.Statewise t
    · simp only [f,ht,↓reduceIte]
      exact continuous_const
    simp only [f,ht,↓reduceIte]
    fun_prop
  have h₀ : f 0 = u := by
    funext t i
    by_cases ht : G.Statewise t
    · simp [f,ht,(hu t).1 ht]
    simp [f,ht,min_eq_right (((hu t).2 ht) i).2]
  have hl : Tendsto f (𝓝[>] 0) (𝓝 u) := by
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h₀] at hh
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hl.eventually h)).exists
  refine ⟨f δ,?_,hd,?_⟩
  · intro t
    refine ⟨fun ht => by funext i; simp [f,ht],fun ht i => ?_⟩
    obtain ⟨ha,hb⟩ := (hu t).2 ht i
    simp only [f,ht,↓reduceIte]
    exact ⟨le_min (ha.trans hb) (ha.trans (le_add_of_nonneg_right hδ.le)),min_le_left _ _⟩
  have all : ∀ᶠ v in 𝓝 u, ∀ t i, v t i ≤ u t i + δ := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).comp (continuous_apply t)).tendsto u).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hδ))
  filter_upwards [all] with v hv h' t i
  by_cases ht : G.Statewise t
  · simp [f,ht,(h' t).1 ht]
  simp only [f,ht,↓reduceIte]
  exact le_min (((h' t).2 ht) i).2 (hv t i)

end UE.Game.Nested.Birth
