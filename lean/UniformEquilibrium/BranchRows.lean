import UniformEquilibrium.BranchDirection
import UniformEquilibrium.NestedRatio

/-! Quantitative estimates for unconditioned transitions. The owner
identity is imposed only on the unilateral action being tested. -/
noncomputable section
namespace UE.Game.SharedContact
open Filter Topology Finset Discounted Occupation Nested Morse UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}
variable (R : SharedContact D η c V C w)

omit [Fintype I] [DecidableEq I] in
private theorem coord_le (hu : ∀ t, 0 < ρ.mass t → f k t ≤ u t k - α k) :
    ρ.mean (f k) ≤ ρ.mean (fun t => u t k) - α k := by
  simpa only [Law.sub,Law.const] using ρ.mono_support hu

include R

/-- Seed estimate, conditioned on an actual minimal joint departure.
There is no indifference condition in this case. -/
theorem seed_raw (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) :
    ∑ i, seedWeights (V s) w i * ρ.mean (f i) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have hd := R.exit_deriv hs hu ha safe ex (fun i h => (joint i h).elim)
  refine le_trans ?_ ((hstat.seed_le_deriv (fun i => (R.box s hs i).2) hl ha
    (R.mean_bound hu ρ s)).trans hd)
  refine sum_le_sum (fun i _ => ?_)
  by_cases hz : seedWeights (V s) w i = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (coord_le (fun t ht =>
    hf i hz t (ex.exit.outside ex.positive t ht))) (seedWeights_nonneg _ _ _)

/-- The conditional inequality remains valid with any inherited
diagonal value, since the owner's mean is zero. -/
theorem owner_conditional (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : ∀ t ∉ C, f k t = u t k - α k)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a {k} q ρ)
    (zero : ρ.mean (f k) = 0) :
    ∑ i, weights (V s) w k seed i * ρ.mean (f i) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have he : ρ.mean (fun t => u t k) = α k := by
    have hh := ρ.congr_support (f := f k) (g := fun t => u t k - α k)
      (fun t ht => hfk t (ex.exit.outside ex.positive t ht))
    rw [zero,Law.sub,Law.const] at hh
    exact sub_eq_zero.mp hh.symm
  have hd := R.exit_deriv hs hu ha safe ex (by
    intro i hi
    have eq := singleton_inj.mp hi
    subst i
    unfold offset
    rw [Law.sub,Law.const,hk,he,sub_self])
  refine le_trans ?_ ((hw.weights_le_deriv hl ha (R.mean_bound hu ρ s) hk he seed).trans hd)
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : i = k
  · subst i
    simp [zero,he]
  by_cases hz : weights (V s) w k seed i = 0
  · simp [hz]
  have hp : 0 ≤ weights (V s) w k seed i := by
    rw [weights,ite_eq_right hi]
    exact seedWeights_nonneg _ _ _
  exact mul_le_mul_of_nonneg_left (coord_le (fun t ht =>
    hf i hi hz t (ex.exit.outside ex.positive t ht))) hp

omit R in
theorem uncondition {μ : I → ℝ} {g : S → ℝ} {y : Mix A s}
    (hex : G.Exit C y q ρ) (hq : 0 ≤ q)
    (hf : ∀ i, μ i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (h : ∑ i, μ i * ρ.mean (f i) ≤ ρ.mean g) :
    ∑ i, μ i * (transition G y).mean (f i) ≤
      (transition G y).mean (fun t => if t ∈ C then 0 else g t) := by
  rw [expect hex g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hq)
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : μ i = 0
  · simp [hi]
  rw [expect_zero hex (hf i hi),mul_left_comm]

theorem seed_unconditional (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hz : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) :
    ∑ i, seedWeights (V s) w i * (transition G (force x a J)).mean (f i) ≤
      (transition G (force x a J)).mean (fun t =>
        if t ∈ C then 0 else G.live V t (u t) - V s w) :=
  uncondition ex.exit ex.positive.le hz (R.seed_raw hs hu ha hl hstat hf safe ex joint)

/-- Owner estimate on the actual unconditioned transition. It also
applies at zero hazard. -/
theorem owner_raw (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      (G.response x k d).mean (fun t => if t ∈ C then 0 else G.live V t (u t) - V s w) := by
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : G.response x k d = transition G (force x a {k}) := by
    rw [response,force_one,show a k = d from Function.update_self _ _ _]
  have hi (t : S) (ht : t ∈ C) : f k t = 0 := by simp [hfk,ht]
  have hz' (i : I) (hn : weights (V s) w k seed i ≠ 0) (t : S) (ht : t ∈ C) :
      f i t = 0 := by
    by_cases h : i = k
    · exact h.symm ▸ hi t ht
    exact hz i h hn t ht
  rw [he] at zero ⊢
  by_cases hp : 0 < hazard G C (force x a {k})
  · have stay : ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) := by
      intro K hK
      have h₀ : K = ∅ := by
        apply card_eq_zero.mp
        have h₁ := card_lt_card hK
        rw [card_singleton] at h₁
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      rw [h₀,show force x a ∅ = x by funext j; simp [force]]
      exact safe.1
    obtain ⟨π,ex⟩ := larger stay (singleton_nonempty k) hp
    rw [expect_zero ex.exit hi] at zero
    have hc := R.owner_conditional hs hu ha hl hw hk (fun t ht => by simp [hfk,ht])
      hf safe ex ((mul_eq_zero.mp zero).resolve_left hp.ne')
    exact uncondition ex.exit hp.le hz' hc
  have st := hazard_closed (le_of_not_gt hp)
  rw [zero_off (fun t ht => by simp only [ht,↓reduceIte]) st]
  apply sum_nonpos
  intro i _
  by_cases hn : weights (V s) w k seed i = 0
  · simp [hn]
  rw [zero_off (hz' i hn) st,mul_zero]

#print axioms owner_raw
#print axioms seed_raw
#print axioms seed_unconditional
end UE.Game.SharedContact
