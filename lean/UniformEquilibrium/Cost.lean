import UniformEquilibrium.OfferJoin

/-!
Cost of an initial payoff quote. The stop probability is charged under
the prescription. The inductive invariant is the guarantee obtainable
at every larger tolerance, which avoids recording accumulated errors at
off-path histories.
-/
noncomputable section
namespace UE
open Filter Finset Detection Topology
open scoped Classical

namespace Detection.Tree
variable {I X : Type} [Fintype X]

theorem prob_le_one (T : Tree I X) : T.prob ≤ 1 := by
  induction T with
  | leaf mark => simp [prob]; split <;> norm_num
  | node o μ t ih =>
    rw [prob]
    exact (μ.mono ih).trans_eq (μ.const 1)
end Detection.Tree

namespace Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

/-- A quote at cost d permits a tree with probability at most d/δ
for every tolerance δ in (d,1]. -/
def HasCost (η : ℝ) (s : S) (u : I → ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ δ : ℝ, d < δ → δ ≤ 1 → ∀ ξ : ℝ, 0 < ξ →
    ∃ T : Test A, δ * T.prob ≤ d ∧ G.Offer s u (δ + 7 * η + ξ) T

def cost (η : ℝ) (s : S) (u : I → ℝ) : ℝ := sInf {d | G.HasCost η s u d}

theorem cost_set_nonempty (η : ℝ) (s : S) (u : I → ℝ) :
    {d | G.HasCost η s u d}.Nonempty :=
  ⟨1, zero_le_one, fun _ h h' => (not_lt.mpr h' h).elim⟩

theorem cost_nonneg (η : ℝ) (s : S) (u : I → ℝ) : 0 ≤ G.cost η s u :=
  le_csInf (G.cost_set_nonempty η s u) (fun _ hd => hd.1)

theorem cost_approx (η : ℝ) (s : S) (u : I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ d, G.HasCost η s u d ∧ d < G.cost η s u + r :=
  exists_lt_of_csInf_lt (G.cost_set_nonempty η s u) (lt_add_of_pos_right _ hr)

variable {G} {s : S} {η d : ℝ} {u : I → ℝ}

theorem HasCost.bound (h : G.HasCost η s u d) : G.cost η s u ≤ d :=
  csInf_le (show BddBelow {d | G.HasCost η s u d} from ⟨0, fun _ ha => ha.1⟩) h

theorem HasCost.shift (h : G.HasCost η s u d) (v : I → ℝ) :
    G.HasCost η s v (d + dist v u) := by
  refine ⟨add_nonneg h.1 dist_nonneg, ?_⟩
  intro δ hd hδ ξ hξ
  obtain ⟨T, hp, ok⟩ := h.2 (δ - dist v u) (by linarith) (by linarith [dist_nonneg (x := v) (y := u)]) ξ hξ
  refine ⟨T, ?_, ok.shift ?_⟩
  · linarith only [hp, mul_le_mul_of_nonneg_left T.prob_le_one
      (show 0 ≤ dist v u from dist_nonneg)]
  intro i
  have hi := dist_le_pi_dist v u i
  rw [Real.dist_eq] at hi
  linarith

variable (G)
theorem cost_dist (η : ℝ) (s : S) (u v : I → ℝ) :
    G.cost η s v ≤ G.cost η s u + dist v u := by
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨d, hc, hd⟩ := G.cost_approx η s u hr
  linarith only [(hc.shift v).bound, hd]

theorem cost_lipschitz (η : ℝ) (s : S) : LipschitzWith 1 (G.cost η s) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := G.cost_dist η s u v
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [G.cost_dist η s v u]⟩

theorem cost_le_one (η : ℝ) (s : S) (u : I → ℝ) : G.cost η s u ≤ 1 :=
  HasCost.bound ⟨zero_le_one, fun _ h h' => (not_lt.mpr h' h).elim⟩

variable [Nonempty I]
theorem err_mono : Monotone G.err := by
  have hi : 0 ≤ (Fintype.card I : ℝ) - 1 := sub_nonneg.mpr (by
    exact_mod_cast Fintype.card_pos (α := I))
  intro p q hpq
  exact mul_le_mul_of_nonneg_left
    (add_le_add hpq (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpq hi))) G.penalty_pos.le

omit [Nonempty I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem err_continuous : Continuous G.err := by
  unfold err
  fun_prop

theorem cost_gap_at (s : S) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ¬ G.Statewise s → ∀ η, η ≤ δ → ∀ u, δ^2 ≤ G.cost η s u := by
  by_cases solved : G.Statewise s
  · exact Eventually.of_forall fun _ h => (h solved).elim
  unfold Statewise at solved
  push Not at solved
  obtain ⟨e, he, bad⟩ := solved
  let L : ℝ → ℝ := fun δ => 2 * (δ + 7 * δ + δ) + G.err δ
  have lim : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous L := by
      unfold L
      exact (show Continuous (fun δ : ℝ => 2 * (δ + 7 * δ + δ)) by fun_prop).add G.err_continuous
    have hz : L 0 = 0 := by simp [L, err]
    simpa only [hz] using (show Tendsto L (𝓝[>] 0) (𝓝 (L 0)) from hc.continuousWithinAt)
  filter_upwards [lim.eventually (gt_mem_nhds he), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hL hp hδ _ η hη u
  change 0 < δ at hp
  change δ < 1 at hδ
  change L δ < e at hL
  apply le_csInf (G.cost_set_nonempty η s u)
  intro d hd
  by_contra! hsmall
  have hdδ : d < δ := by nlinarith
  obtain ⟨T, ht, ok⟩ := hd.2 δ hdδ hδ.le δ hp
  have hprob : T.prob ≤ δ := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht, hsmall]
  obtain ⟨v, bv, σ, N, pn, works⟩ := ok.anchor
  have hle : 2 * (δ + 7 * η + δ) + G.err T.prob ≤ e := by
    dsimp [L] at hL
    linarith only [hη, hL, G.err_mono hprob]
  refine bad v bv ⟨σ, N, pn, fun n hn i => ?_⟩
  obtain ⟨hl, hh⟩ := works n hn i
  exact ⟨hl.trans (by linarith), fun τ hd' => (hh τ hd').trans (by linarith)⟩

/-- All unsolved states share the same lower bound, even for quotes
outside the payoff boxes. -/
theorem cost_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ s, ¬ G.Statewise s → ∀ η, η ≤ δ →
      ∀ u, δ^2 ≤ G.cost η s u := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧
      ∀ s, ¬ G.Statewise s → ∀ η, η ≤ δ → ∀ u, δ^2 ≤ G.cost η s u := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), eventually_all.mpr G.cost_gap_at]
        with δ hp hl hδ
    exact ⟨hp, hl, hδ⟩
  exact h.exists

#print axioms cost_gap
#print axioms cost_lipschitz
end Game
end UE
