import UniformEquilibrium.Cost

/-! The dynamic inequality for the cost. The next quote may depend on
the entire public outcome. A common shift of all active quotes cancels
from comparisons between supported actions. -/
noncomputable section
namespace UE.Game
open Filter Finset Detection Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- A label meets the enlarged reward bounds at an unresolved state.
At a solved state it is a fixed solution. -/
def Label (m : S → I → ℝ) (η : ℝ) (s : S) (w : I → ℝ) : Prop :=
  (G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s w e) ∧
  (¬ G.Statewise s → ∀ i, m s i - 3 * η ≤ w i ∧ |w i| ≤ G.B + 3)

/-- The only one-stage conditions used by the dynamic inequality. -/
structure Feasible (m : S → I → ℝ) (η : ℝ) (x : Mix A s)
    (W : Joint A s → S → I → ℝ) (Y : I → ℝ) : Prop where
  label : ∀ a, 0 < (joint x).mass a → ∀ t, G.Label m η t (W a t)
  indiff : ∀ i d, 0 < (x i).mass d →
    (play i x d).mean (fun a => (G.move s a).mean (fun t => W a t i)) = Y i
  omitted : ∀ i d, (x i).mass d = 0 →
    (play i x d).mean (fun a => (G.move s a).mean (fun t => m t i)) ≤ Y i + 6 * η

def live (F : S → (I → ℝ) → ℝ) (s : S) (u : I → ℝ) : ℝ :=
  if G.Statewise s then 0 else F s u

theorem live_nonneg {F : S → (I → ℝ) → ℝ} (h : ∀ t v, 0 ≤ F t v)
    (s : S) (u : I → ℝ) : 0 ≤ G.live F s u := by
  unfold live
  split
  · exact le_rfl
  · exact h s u

variable {G} {m : S → I → ℝ} {η : ℝ} {x : Mix A s}
    {W : Joint A s → S → I → ℝ} {Y : I → ℝ}

theorem Feasible.mean (h : G.Feasible m η x W Y) (i : I) :
    G.forecast x (fun a t => W a t i) = Y i := by
  rw [forecast, disintegrate i]
  exact ((x i).congr_support (g := fun _ => Y i) (h.indiff i)).trans ((x i).const _)

omit [Fintype S] in
theorem supported_play {i : I} {d : A s i} {a : Joint A s} (ha : 0 < (play i x d).mass a) :
    a i = d ∧ (0 < (joint x).mass a ↔ 0 < (x i).mass d) := by
  rw [play_mass] at ha
  have he : a i = d := by
    by_contra hn
    simp [hn] at ha
  rw [ite_eq_left he, one_mul] at ha
  refine ⟨he, ?_⟩
  change 0 < ∏ j, (x j).mass (a j) ↔ _
  rw [← mul_prod_erase _ _ (mem_univ i), he, mul_pos_iff_of_pos_right ha]

/-- At unsupported outcomes use the cap less the full common allowance.
The cap is needed only for the unique owner of an unsupported action
reachable by a unilateral deviation. -/
def shifted (m : S → I → ℝ) (η : ℝ) (x : Mix A s) (W : Joint A s → S → I → ℝ)
    (z : I → ℝ) (a : Joint A s) (t : S) (i : I) : ℝ :=
  if 0 < (joint x).mass a then W a t i + z i else m t i - 7 * η

theorem Feasible.shifted_mean (h : G.Feasible m η x W Y) (z : I → ℝ) (i : I) :
    G.forecast x (fun a t => shifted m η x W z a t i) = (Y + z) i := by
  rw [G.forecast_congr x (g := fun a t => W a t i + z i)
    (fun a ha _ => by simp [shifted, ha]), forecast_add, forecast_const, h.mean]
  rfl

theorem Feasible.shifted_best (h : G.Feasible m η x W Y)
    {z : I → ℝ} (hz : ∀ i, |z i| ≤ η) (i : I) (d : A s i) :
    G.forecast (Function.update x i (Discounted.pure d))
      (fun a t => shifted m η x W z a t i) ≤ (Y + z) i := by
  by_cases hd : 0 < (x i).mass d
  · rw [G.forecast_congr _ (g := fun a t => W a t i + z i)
        (fun a ha _ => by
          have hp := (supported_play (x := x) (i := i) (d := d) ha).2.mpr hd
          simp [shifted, hp]), forecast_add, forecast_const]
    exact (add_le_add_left (h.indiff i d hd).le _)
  rw [G.forecast_congr _ (g := fun _ t => m t i - 7 * η)
      (fun a ha _ => by
        have hp := mt (supported_play (x := x) (i := i) (d := d) ha).2.mp hd
        simp [shifted, hp]), forecast_sub, forecast_const]
  have hb : G.forecast (Function.update x i (Discounted.pure d))
      (fun _ t => m t i) ≤ Y i + 6 * η :=
    h.omitted i d (le_antisymm (le_of_not_gt hd) ((x i).pos d))
  rw [Pi.add_apply]
  linarith only [hb, (abs_le.mp (hz i)).1]

theorem Label.offer {u : I → ℝ} (hu : G.Label m η s u) (cap : G.Cap m)
    (hη : 0 ≤ η) (ltη : η ≤ 1) {z : I → ℝ} (hz : ∀ i, |z i| ≤ η)
    {δ ξ r : ℝ} (hδ : 0 < δ) (ltδ : δ ≤ 1) (hξ : 0 < ξ) (hr : 0 < r) :
    ∃ T : Test A, δ * T.prob ≤ G.live (G.cost η) s (u + z) + r ∧
      G.Offer s (u + z) (δ + 7 * η + ξ) T := by
  by_cases hs : G.Statewise s
  · refine ⟨.leaf false, by simpa [Tree.prob, live, hs] using hr.le,
      (hu.1 hs ξ hξ).offer.shift ?_⟩
    intro i
    rw [Pi.add_apply, add_sub_cancel_left]
    linarith only [hη, hz i, hδ]
  rw [live, ite_eq_right hs]
  obtain ⟨d, hc, hd⟩ := G.cost_approx η s (u + z) hr
  by_cases small : d < δ
  · obtain ⟨T, ht, ok⟩ := hc.2 δ small ltδ ξ hξ
    exact ⟨T, ht.trans hd.le, ok⟩
  refine ⟨.leaf true, by simp only [Tree.prob, ↓reduceIte, mul_one]; linarith,
    cap.stop hξ (by positivity) ?_ ?_⟩
  · intro i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by linarith only [(hu.2 hs i).2, hz i, ltη])
  intro i
  rw [Pi.add_apply]
  linarith only [(hu.2 hs i).1, (abs_le.mp (hz i)).1, hδ, hη]

variable [∀ t i, Nonempty (A t i)]
theorem Feasible.shifted_cost (h : G.Feasible m η x W Y) (cap : G.Cap m)
    (hη : 0 ≤ η) (ltη : η ≤ 1) {z : I → ℝ} (hz : ∀ i, |z i| ≤ η) :
    G.cost η s (Y + z) ≤
      G.forecast x (fun a t => G.live (G.cost η) t (W a t + z)) := by
  let D := fun a t => G.live (G.cost η) t (W a t + z)
  have pd (a t) : 0 ≤ D a t := G.live_nonneg (G.cost_nonneg η) _ _
  apply le_of_forall_pos_le_add
  intro r hr
  apply HasCost.bound
  have p : 0 ≤ G.forecast x D :=
    Law.nonneg _ fun a => (G.move s a).nonneg (pd a)
  refine ⟨add_nonneg p hr.le, ?_⟩
  intro δ hd lδ ξ hξ
  have hδ : 0 < δ := lt_trans (add_pos_of_nonneg_of_pos p hr) hd
  let L := shifted m η x W z
  have child (a : Joint A s) (t : S) : ∃ T : Test A, δ * T.prob ≤ D a t + r ∧
      (0 < (joint x).mass a → G.Offer t (L a t) (δ + 7 * η + ξ / 2) T) := by
    by_cases ha : 0 < (joint x).mass a
    · obtain ⟨T, ht, ok⟩ := (h.label a ha t).offer cap hη ltη hz hδ lδ (half_pos hξ) hr
      have eq : L a t = W a t + z := by ext i; simp [L, shifted, ha]
      exact ⟨T, ht, fun _ => eq.symm ▸ ok⟩
    exact ⟨.leaf false, by simpa [Tree.prob] using add_nonneg (pd a t) hr.le,
      fun hp => (ha hp).elim⟩
  choose T hT using child
  obtain ⟨R, hp, ok⟩ := offer_join cap L (Y + z) T (half_pos hξ)
    (fun a ha t => (hT a t).2 ha)
    (fun a ha t i => by simp only [L, shifted, ite_eq_right ha]; linarith only [hδ])
    (h.shifted_mean z) (h.shifted_best hz)
  refine ⟨R, ?_, ?_⟩
  · rw [hp, ← forecast_mul]
    have hb := G.forecast_mono x (f := fun a t => δ * (T a t).prob)
      (g := fun a t => D a t + r) (fun a _ t => (hT a t).1)
    rw [forecast_add, forecast_const] at hb
    exact hb
  rwa [show δ + 7 * η + ξ = δ + 7 * η + ξ / 2 + ξ / 2 by ring]

#print axioms Feasible.shifted_cost
end UE.Game
