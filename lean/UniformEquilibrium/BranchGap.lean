import UniformEquilibrium.BranchRows

/-! Uniform contact gaps. New exterior labels can start at the contact
itself. At a simultaneous birth the loss on exits from the entire pending
set absorbs a small overshoot by newly exterior siblings. -/
noncomputable section
namespace UE.Game.SharedContact
open Filter Topology Finset Discounted Occupation Nested Morse UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b g κ : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}

theorem finite_gap {v : S → ℝ} (h : ∀ t ∉ H, v t < b) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∉ H, v t < b - g := by
  have he : ∀ᶠ g : ℝ in 𝓝 0, ∀ t ∉ H, v t < b - g := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    filter_upwards [eventually_lt_nhds (sub_pos.mpr (h t ht))] with r hr
    linarith only [hr]
  exact ((show ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

/-- Direct bound with the hazard measured on the old, possibly
larger, class. -/
theorem exterior_gap {v : S → ℝ} (p : Law S) (sub : C ⊆ H)
    (low : ∀ t ∉ C, v t ≤ b) (gap : ∀ t ∉ H, v t ≤ b - g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside H) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ C
  · simp [ht,outside,sub ht]
  by_cases hm : t ∈ H
  · simp [ht,outside,hm,low t ht]
  simp only [outside,ht,hm,↓reduceIte,mul_one]
  linarith only [gap t hm]

theorem direct_gap {v : S → ℝ} (p : Law S) (gap : ∀ t ∉ C, v t ≤ b - g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside C) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ C
  · simp [ht,outside]
  simp only [outside,ht,↓reduceIte,mul_one]
  linarith only [gap t ht]

theorem sibling_gap {v : S → ℝ} (p : Law S) (sub : C ⊆ H)
    (hg : 0 < g) (ratio : p.mean (outside C) ≤ κ * p.mean (outside H))
    (near : ∀ t ∈ H, t ∉ C → v t ≤ b + g)
    (low : ∀ t ∉ H, v t ≤ b - 2 * κ * g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside C) := by
  have ht : p.mean (fun t => if t ∈ C then 0 else v t - b) ≤
      p.mean (fun t => g * outside C t - (2*κ*g) * outside H t) := by
    apply Law.mono
    intro t
    by_cases hc : t ∈ C
    · simp [hc,outside,sub hc]
    by_cases hh : t ∈ H
    · simp only [hc,hh,outside,↓reduceIte,mul_one,mul_zero,sub_zero]
      linarith only [near t hh hc]
    simp only [hc,hh,outside,↓reduceIte,mul_one]
    linarith only [low t hh,hg]
  rw [Law.sub,Law.smul,Law.smul] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left ratio hg.le]

/-- At the seed the lower bound is retained for every later admissible
product with no higher coordinate minima. -/
def SeedGap (G : Game A) (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) (u : S → I → ℝ) (b g : ℝ) : Prop :=
  ∀ α ≤ w, ∀ s ∈ C, ∀ x : Mix A s, G.Admits D.m α η C x →
    (∀ k d, (G.response x k d).mean (fun t =>
      if t ∈ C then 0 else G.live V t (u t) - b) ≤ -g * chance G C x k d) ∧
    ∀ a J q π, G.MinimalExit C x a J q π →
      π.mean (fun t => G.live V t (u t) - b) ≤ -g

theorem seed_gap_of_ratio
    (sub : C ⊆ H) (hg : 0 < g)
    (ratio : ∀ s ∈ C, ∀ x : Mix A s, G.Admits D.m w η H x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
      hazard G C (force x a J) ≤ κ * hazard G H (force x a J))
    (near : ∀ t ∈ H, t ∉ C → G.live V t (u t) ≤ b + g)
    (low : ∀ t ∉ H, G.live V t (u t) ≤ b - 2 * κ * g) :
    SeedGap G D η V C w u b g := by
  intro α ha s hs x hx
  have safe : G.Admits D.m w η H x := ⟨hx.1.mono sub,
    fun i d => (hx.2 i d).trans (add_le_add_left (ha i) _)⟩
  have h (a : Joint A s) (J : Finset I) (st : ∀ K, K ⊂ J → G.Stays C (force x a K)) :=
    sibling_gap (transition G (force x a J)) sub hg (ratio s hs x safe a J st) near low
  constructor
  · intro k d
    obtain ⟨z,_⟩ := (joint x).some_mass
    let a := Function.update z k d
    have stay : ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) := by
      intro K hK
      have h₀ : K = ∅ := by
        apply card_eq_zero.mp
        have h₁ := card_lt_card hK
        rw [card_singleton] at h₁
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      rw [h₀,show force x a ∅ = x by funext j; simp [force]]
      exact hx.1
    have he := h a {k} stay
    rw [force_one,show a k = d from Function.update_self _ _ _] at he
    exact he
  intro a J q π ex
  have he := h a J ex.stay
  rw [expect ex.exit,show (transition G (force x a J)).mean (outside C) = q from
    hazard_eq ex.exit,mul_comm (-g)] at he
  exact le_of_mul_le_mul_left he ex.positive

theorem seed_gap_near (P : Landscape D η c V)
    (bot : Top.Bottom (G.Edge D.m w (3*η) H) H C)
    (near : ∀ t ∈ H, t ∉ C → G.live V t (u t) ≤ b)
    (low : ∀ t ∉ H, G.live V t (u t) < b) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g := by
  obtain ⟨κ,hκ,ratio⟩ := bottom_ratio bot (show η < 3*η by linarith only [P.small.1])
  obtain ⟨δ,hδ,hl⟩ := finite_gap low
  let g := δ / (2 * κ)
  have hg : 0 < g := div_pos hδ (by positivity)
  have he : 2 * κ * g = δ := mul_div_cancel₀ _ (by positivity)
  have hc (t : S) : Continuous (fun v : S → I → ℝ => G.live V t (v t)) := by
    by_cases ht : G.Statewise t
    · simp only [live,ht,↓reduceIte]
      exact continuous_const
    simp only [live,ht,↓reduceIte]
    exact (P.potential.smooth t).continuous.comp (continuous_apply t)
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ t ∈ H, t ∉ C → G.live V t (v t) ≤ b + g := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht =>
      eventually_all.mpr fun hn => ?_
    exact ((hc t).tendsto u).eventually
      (ge_mem_nhds ((near t ht hn).trans_lt (lt_add_of_pos_right _ hg)))
  have h₂ : ∀ᶠ v in 𝓝 u, ∀ t ∉ H, G.live V t (v t) ≤ b - 2*κ*g := by
    rw [he]
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    exact ((hc t).tendsto u).eventually (ge_mem_nhds (hl t ht))
  refine ⟨g,hg,?_⟩
  filter_upwards [h₁,h₂] with v hv hv'
  exact seed_gap_of_ratio bot.2.1 hg ratio hv hv'

theorem seed_bound (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, seedWeights (V s) w i * ρ.mean (f i) ≤ -g :=
  (R.seed_raw hs hu ha hl hstat hf safe ex joint).trans ((gap α ha s hs x safe).2 a J q ρ ex)

theorem owner_bound (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      -g * chance G C x k d :=
  (R.owner_raw hs hu ha hl hw hk hfk hz hf safe zero).trans ((gap α ha s hs x safe).1 k d)

/-- This applies throughout the replacement of the newly exterior
labels, including the initial endpoint on the old contact level. -/
theorem owner_moving (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (sub : C ⊆ H) (low : ∀ t ∉ C, G.live V t (u t) ≤ V s w)
    (gap : ∀ t ∉ H, G.live V t (u t) ≤ V s w - g) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      -g * chance G H x k d :=
  (R.owner_raw hs hu ha hl hw hk hfk hz hf safe zero).trans
    (exterior_gap (G.response x k d) sub low gap)

#print axioms seed_gap_near
#print axioms owner_moving
#print axioms seed_bound
end UE.Game.SharedContact

namespace UE.Game.Block
open Filter Topology SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem seed_gap (B : Block D η c V H C b w u) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g := by
  refine seed_gap_near B.land B.bottom (fun t ht _ => ?_) B.low
  simp [live,B.unsolved t ht,B.fixed t ht,B.level t ht]

#print axioms seed_gap
end UE.Game.Block
