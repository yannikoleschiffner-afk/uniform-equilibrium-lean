import UniformEquilibrium.StageTree

/-!
The comparisons at the root of a finite test. A single prescribed profile
works at all sufficiently long horizons. Its choice may depend on the
selector. Only the auxiliary resampling law may depend on the deviation
and the actual horizon.
-/
noncomputable section
namespace UE.Game
open Filter Finset Detection Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

def penalty : ℝ := 2 * G.B + 6

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem penalty_pos : 0 < G.penalty := by
  unfold penalty
  linarith [G.nonneg]

def Offer (s : S) (u : I → ℝ) (e : ℝ) (T : Test A) : Prop :=
  ∀ b : Judge A, ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop, ∀ i,
    u i - e - G.penalty * T.prob ≤ avg (G.stream s σ i) n ∧
    ∀ τ, Deviation σ τ i → ∃ ν : Sampling A,
      avg (G.stream s τ i) n ≤ u i + e + G.penalty * T.loss b i ν

variable {G} {s : S} {u w : I → ℝ} {e f : ℝ} {T : Test A}

theorem Offer.shift (h : G.Offer s u e T) (hw : ∀ i, |w i - u i| + e ≤ f) :
    G.Offer s w f T := by
  intro b
  obtain ⟨σ, ok⟩ := h b
  refine ⟨σ, ?_⟩
  filter_upwards [ok] with n hn i
  obtain ⟨hl, hh⟩ := hn i
  have ha := hw i
  refine ⟨by linarith only [hl, ha, le_abs_self (w i - u i)], ?_⟩
  intro τ hd
  obtain ⟨ν, hu⟩ := hh τ hd
  exact ⟨ν, by linarith only [hu, ha, neg_le_abs (w i - u i)]⟩

def idle (A : S → I → Type) [∀ s i, Fintype (A s i)] (s : S) : Sampling A :=
  fun _ => Discounted.pure (.inl s)

theorem Anchor.offer (h : G.Anchor s u e) : G.Offer s u e (.leaf false) := by
  intro b
  obtain ⟨σ, N, _, ok⟩ := h
  refine ⟨σ, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn i
  obtain ⟨hl, hu⟩ := ok n hn i
  refine ⟨by simpa [Tree.prob, sub_le_iff_le_add] using hl, fun τ hd => ⟨idle A s, ?_⟩⟩
  simpa [Tree.loss, Tree.expect, Tree.event] using hu τ hd

theorem Cap.stop {m : S → I → ℝ} (h : G.Cap m) {ξ : ℝ} (hξ : 0 < ξ)
    (he : 0 ≤ e) (hw : ∀ i, |u i| ≤ G.B + 5)
    (hm : ∀ i, m s i + ξ ≤ u i + e) :
    G.Offer s u e (.leaf true) := by
  intro b
  obtain ⟨σ, ok⟩ := h s (b []) ξ hξ
  refine ⟨σ, ?_⟩
  filter_upwards [ok, eventually_gt_atTop 0] with n hn pn i
  obtain ⟨hl, hu⟩ := abs_le.mp (hw i)
  constructor
  · have hb := (abs_le.mp (avg_bound (G.stream_bound s σ i) pn)).1
    simp only [Tree.prob, ↓reduceIte, mul_one, penalty]
    linarith
  intro τ hd
  refine ⟨idle A s, ?_⟩
  by_cases eq : b [] = i
  · subst i
    simpa [Tree.loss, Tree.expect, Tree.event] using (hn τ hd).trans (hm (b []))
  · have hb := (abs_le.mp (avg_bound (G.stream_bound s τ i) pn)).2
    simp [Tree.loss, Tree.expect, Tree.event, eq, penalty]
    linarith

variable [Nonempty I]

def err (G : Game A) (p : ℝ) : ℝ :=
  G.penalty * (p + Real.sqrt (((Fintype.card I : ℝ) - 1) * p))

theorem Offer.anchor (h : G.Offer s u e T) :
    ∃ v, (∀ i, |v i| ≤ G.B) ∧ G.Anchor s v (2*e + G.err T.prob) := by
  obtain ⟨b, hb⟩ := T.exists_selector
  obtain ⟨σ, ok⟩ := h b
  obtain ⟨N, pn⟩ := eventually_atTop.mp (ok.and (eventually_gt_atTop 0))
  refine ⟨fun i => avg (G.stream s σ i) N,
    fun i => avg_bound (G.stream_bound s σ i) (pn _ le_rfl).2,
    σ, N, (pn _ le_rfl).2, ?_⟩
  have upper (n) (hn : N ≤ n) (i) (τ) (hd : Deviation σ τ i) :
      avg (G.stream s τ i) n ≤ u i + e +
        G.penalty * Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) := by
    obtain ⟨ν, hu⟩ := ((pn n hn).1 i).2 τ hd
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hb i ν)
      G.penalty_pos.le) _)
  intro n hn i
  unfold err
  constructor
  · linarith only [upper N le_rfl i σ (fun _ _ => rfl), ((pn n hn).1 i).1]
  intro τ hd
  linarith only [upper n hn i τ hd, ((pn N le_rfl).1 i).1]

end UE.Game
