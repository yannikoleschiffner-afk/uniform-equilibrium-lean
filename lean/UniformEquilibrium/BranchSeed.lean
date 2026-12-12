import UniformEquilibrium.BranchGap
import UniformEquilibrium.NestedStart

/-! The birth contact has a stationary gradient. Its diagonal
need not vanish, even when it is used as an owner contact. -/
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


theorem direct_seed_gap (h : ∀ t ∉ C, G.live V t (u t) ≤ b - g) :
    SeedGap G D η V C w u b g := by
  intro α ha s hs x hx
  refine ⟨fun i d => direct_gap (G.response x i d) h,fun a J q π ex => ?_⟩
  have he := direct_gap (transition G (force x a J)) h
  rw [expect ex.exit,show (transition G (force x a J)).mean (outside C) = q from
    hazard_eq ex.exit,mul_comm (-g)] at he
  exact le_of_mul_le_mul_left he ex.positive

variable (R : SharedContact D η c V C w)
include R

theorem seed_owner_bound
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → seedWeights (V s) w i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, seedWeights (V s) w i * (G.response x k d).mean (f i) ≤
      -g * chance G C x k d := by
  refine le_trans ?_ ((gap α ha s hs x safe).1 k d)
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : G.response x k d = transition G (force x a {k}) := by
    rw [response,force_one,show a k = d from Function.update_self _ _ _]
  have hi (t : S) (ht : t ∈ C) : f k t = 0 := by simp [hfk,ht]
  have hz' (i : I) (hn : seedWeights (V s) w i ≠ 0) (t : S) (ht : t ∈ C) : f i t = 0 := by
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
    have neutral (i : I) (h : ({k} : Finset I) = {i}) : π.mean (offset w u i) = 0 := by
      have eq := singleton_inj.mp h
      subst i
      refine (π.congr_support (g := f k) ?_).trans ((mul_eq_zero.mp zero).resolve_left hp.ne')
      intro t ht
      simp [offset,hk,hfk,ex.exit.outside hp t ht]
    have hd := R.exit_deriv hs hu ha safe ex neutral
    refine uncondition ex.exit hp.le hz' (le_trans ?_
      ((hstat.seed_le_deriv (fun i => (R.box s hs i).2) hl ha (R.mean_bound hu π s)).trans hd))
    refine sum_le_sum fun i _ => ?_
    by_cases hi' : seedWeights (V s) w i = 0
    · simp [hi']
    have huv : π.mean (f i) ≤ π.mean (fun t => u t i - α i) := by
      apply Law.mono_support
      intro t ht
      by_cases h : i = k
      · subst i
        simp [hfk,ex.exit.outside hp t ht]
      exact hf i h hi' t (ex.exit.outside hp t ht)
    rw [Law.sub,Law.const] at huv
    exact mul_le_mul_of_nonneg_left huv (seedWeights_nonneg _ _ _)
  have st := hazard_closed (le_of_not_gt hp)
  rw [zero_off (fun t ht => by simp only [ht,↓reduceIte]) st]
  apply sum_nonpos
  intro i _
  by_cases hn : seedWeights (V s) w i = 0
  · simp [hn]
  rw [zero_off (hz' i hn) st,mul_zero]

theorem joint_loss {L : Finset I}
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (support : ∀ i, seedWeights (V s) w i ≠ 0 → i ∈ L)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x)
    (gap : SeedGap G D η V C w u (V s w) g) (hg : 0 < g) :
    JointLoss G C s (fun t => ∑ i ∈ L, seedWeights (V s) w i * f i t) x := by
  intro a J q π ex hj
  rw [mean_linear]
  have eq : ∑ i ∈ L, seedWeights (V s) w i * π.mean (f i) =
      ∑ i, seedWeights (V s) w i * π.mean (f i) := by
    apply sum_subset (subset_univ L)
    intro i _ hi
    have h : seedWeights (V s) w i = 0 := by_contra (fun hn => hi (support i hn))
    rw [h,zero_mul]
  rw [eq]
  exact (R.seed_bound hs hu ha hl hstat hf safe ex hj gap).trans_lt (neg_neg_of_pos hg)

#print axioms joint_loss
#print axioms seed_owner_bound
end UE.Game.SharedContact
