import UniformEquilibrium.Offer

/-! Composition lemma for continuation payoffs. Unsupported actions are
punished from the actual successor state, including solved states. -/
noncomputable section
namespace UE.Game
open Filter Finset Detection Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem forecast_add (x : Mix A s) (f g : Joint A s → S → ℝ) :
    G.forecast x (fun a t => f a t + g a t) = G.forecast x f + G.forecast x g := by
  simp only [forecast, Law.add]
theorem forecast_sub (x : Mix A s) (f g : Joint A s → S → ℝ) :
    G.forecast x (fun a t => f a t - g a t) = G.forecast x f - G.forecast x g := by
  simp only [forecast, Law.sub]
theorem forecast_const (x : Mix A s) (c : ℝ) :
    G.forecast x (fun _ _ => c) = c := by
  simp only [forecast, Law.const]
theorem forecast_mul (x : Mix A s) (c : ℝ) (f : Joint A s → S → ℝ) :
    G.forecast x (fun a t => c * f a t) = c * G.forecast x f := by
  simp only [forecast, Law.smul]
theorem forecast_mono (x : Mix A s) {f g : Joint A s → S → ℝ}
    (h : ∀ a, 0 < (joint x).mass a → ∀ t, f a t ≤ g a t) :
    G.forecast x f ≤ G.forecast x g :=
  Law.mono_support _ fun a ha => (G.move s a).mono (h a ha)

theorem forecast_congr (x : Mix A s) {f g : Joint A s → S → ℝ}
    (h : ∀ a, 0 < (joint x).mass a → ∀ t, f a t = g a t) :
    G.forecast x f = G.forecast x g :=
  Law.congr_support _ fun a ha => congrArg (G.move s a).mean (funext (h a ha))

theorem future_eq (s : S) (ρ : Profile A) (i : I) (n : ℕ) :
    G.future s ρ i n = G.forecast (s := s) (fun j => ρ j [] s)
      (fun a t => avg (G.stream t (after ρ s a) i) n) := rfl

variable {G}

omit [Fintype S] in
theorem unsupported_owner (x : Mix A s) (a : Joint A s) (h : ¬ 0 < (joint x).mass a) :
    ∃ k : I, ∀ i (y : Mix A s), (∀ j, j ≠ i → y j = x j) →
      0 < (joint y).mass a → k = i := by
  have hz : (joint x).mass a = 0 := le_antisymm (le_of_not_gt h) ((joint x).pos _)
  obtain ⟨k, _, hk⟩ := prod_eq_zero_iff.mp hz
  refine ⟨k, fun i y hy hp => ?_⟩
  by_contra ne
  exact hp.ne' (prod_eq_zero (mem_univ k) (by rw [hy k ne]; exact hk))

/-- The upper comparison at a child is needed only for a player who could
have reached the observed joint action unilaterally. -/
theorem child_profiles {x : Mix A s} {a : Joint A s} {t : S} {w : I → ℝ}
    {m : S → I → ℝ} {e ξ : ℝ} {T : Test A}
    (cap : G.Cap m) (hξ : 0 < ξ)
    (hon : 0 < (joint x).mass a → G.Offer t w e T)
    (hoff : ¬ 0 < (joint x).mass a → ∀ i, m t i + ξ ≤ w i + e)
    (b : Judge A) :
    ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop, ∀ i,
      (0 < (joint x).mass a →
        w i - e - G.penalty * T.prob ≤ avg (G.stream t σ i) n) ∧
      ∀ y : Mix A s, (∀ j, j ≠ i → y j = x j) → 0 < (joint y).mass a →
      ∀ τ, Deviation σ τ i → ∃ ν : Sampling A,
          avg (G.stream t τ i) n ≤ w i + e + G.penalty * T.loss b i ν := by
  by_cases ha : 0 < (joint x).mass a
  · obtain ⟨σ, ok⟩ := hon ha b
    refine ⟨σ, ?_⟩
    filter_upwards [ok] with n hn i
    exact ⟨fun _ => (hn i).1, fun _ _ _ => (hn i).2⟩
  obtain ⟨k, hk⟩ := unsupported_owner x a ha
  obtain ⟨σ, ok⟩ := cap t k ξ hξ
  refine ⟨σ, ?_⟩
  filter_upwards [ok] with n hn i
  refine ⟨fun h => (ha h).elim, ?_⟩
  intro y hy hp τ hd
  have eq := hk i y hy hp
  subst i
  exact ⟨idle A t, (hn τ hd).trans ((hoff ha k).trans (le_add_of_nonneg_right
    (mul_nonneg G.penalty_pos.le (T.loss_nonneg _ _ _))))⟩

private theorem next_eventually {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P (n+1)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop N] with n hn
  cases n with
  | zero => omega
  | succ k => exact hN k (by omega)

variable [∀ t i, Nonempty (A t i)]

/-- A common test for all selector-dependent strategies. There is no
dependence of the test on the precision lost on the first stage. -/
theorem offer_join {x : Mix A s} {m : S → I → ℝ} (cap : G.Cap m)
    (W : Joint A s → S → I → ℝ) (Y : I → ℝ) (T : Joint A s → S → Test A)
    {e ξ : ℝ} (hξ : 0 < ξ)
    (hon : ∀ a, 0 < (joint x).mass a → ∀ t, G.Offer t (W a t) e (T a t))
    (hoff : ∀ a, ¬ 0 < (joint x).mass a → ∀ t i, m t i + ξ ≤ W a t i + e)
    (hme : ∀ i, G.forecast x (fun a t => W a t i) = Y i)
    (hbest : ∀ i (d : A s i), G.forecast (Function.update x i (Discounted.pure d))
      (fun a t => W a t i) ≤ Y i) :
    ∃ R : Test A, R.prob = G.forecast x (fun a t => (T a t).prob) ∧
      G.Offer s Y (e + ξ) R := by
  obtain ⟨R, hp, pick⟩ := G.stage_tree x T
  refine ⟨R, hp, fun b => ?_⟩
  obtain ⟨c, hc⟩ := pick b
  choose F hF using fun a t => child_profiles (G := G) (x := x) (a := a)
    (w := W a t) (T := T a t) (t := t) (e := e) cap hξ
    (fun ha => hon a ha t) (fun ha => hoff a ha t) (c a t)
  obtain ⟨σ, hσ, ht⟩ := assemble x F
  refine ⟨σ, next_eventually ?_⟩
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (hF a)),
    G.future_close hξ] with n hn close i
  constructor
  · have low : Y i - e - G.penalty * R.prob ≤ G.future s σ i n := by
      rw [future_eq]
      have eq : (fun j => σ j [] s) = x := funext hσ
      rw [eq, hp, ← hme i]
      have h := G.forecast_mono x
        (f := fun a t => W a t i - e - G.penalty * (T a t).prob)
        (g := fun a t => avg (G.stream t (after σ s a) i) n)
        (fun a ha t => by
          rw [ht, G.continuation_eq]
          exact (hn a t i).1 ha)
      simpa only [forecast_sub, forecast_const, forecast_mul] using h
    linarith only [low, (abs_le.mp (close s σ i)).1]
  intro τ hd
  let y : Mix A s := fun j => τ j [] s
  have hy : ∀ j, j ≠ i → y j = x j := by
    intro j hj
    unfold y
    rw [hd j hj, hσ]
  have next (a : Joint A s) (t : S) :
      ∃ ν : Sampling A, 0 < (joint y).mass a →
        avg (G.stream t (after τ s a) i) n ≤ W a t i + e +
          G.penalty * (T a t).loss (c a t) i ν := by
    by_cases ha : 0 < (joint y).mass a
    · have hdev := dev_after hd s a
      rw [ht] at hdev
      obtain ⟨ρ, hρ, eq⟩ := G.continuation_dev (F a) hdev t
      obtain ⟨ν, ok⟩ := (hn a t i).2 y hy ha ρ hρ
      exact ⟨ν, fun _ => by rw [eq]; exact ok⟩
    exact ⟨idle A s, fun h => (ha h).elim⟩
  choose ν hν using next
  obtain ⟨μ, hμ⟩ := hc i y hy ν
  refine ⟨μ, ?_⟩
  have hu := G.forecast_mono y
    (f := fun a t => avg (G.stream t (after τ s a) i) n)
    (g := fun a t => W a t i + e + G.penalty * (T a t).loss (c a t) i (ν a t))
    (fun a ha t => hν a t ha)
  rw [forecast_add, forecast_add, forecast_const, forecast_mul, ← hμ] at hu
  have bd : G.forecast y (fun a t => W a t i) ≤ Y i :=
    mixed_le i hy (f := fun a => (G.move s a).mean (fun t => W a t i)) (hbest i)
  have hc' : avg (G.stream s τ i) (n+1) - G.forecast y
      (fun a t => avg (G.stream t (after τ s a) i) n) ≤ ξ :=
    (abs_le.mp (close s τ i)).2
  linarith only [hu, bd, hc']

#print axioms offer_join
end UE.Game
