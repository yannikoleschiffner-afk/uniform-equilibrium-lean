import UniformEquilibrium.NestedBirth
import UniformEquilibrium.NestedContact

/-! Continuation of the birth indices to the open components just above
the event. The account uses a fixed upper envelope of all nearby exterior
inputs, while the actual payoffs and the free contacts move. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w α : I → ℝ} {u v E : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {y : I → I → ℝ}

abbrev Args (I S : Type) := (I → ℝ) × (I → I → ℝ) × (S → I → ℝ)

/-- Free owners use the derivative at their own point. On a frozen
owner the point remains the seed. -/
def rise (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (E : S → I → ℝ)
    (Q : (I → ℝ) → ℝ) (p : Args I S) : Scheme I S where
  book := Account.initial C (members D η C w) (seedWeights Q w) (delta C w E)
  low i := if i ∈ members D η C w then Scheme.delta D.m η p.1 i
    else delta C p.1 p.2.2 i
  high := delta C p.1 p.2.2
  ray _ := outside C
  row i := weights Q (p.2.1 i) i (seedWeights Q w)
  seed_nonneg := seedWeights_nonneg _ _
  row_nonneg i := weights_nonneg _ _ _ (seedWeights_nonneg _ _ i)
  diagonal _ := weights_self _ _ _ _

theorem rise_family (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (E : S → I → ℝ) {Q : (I → ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    Scheme.Family (rise D η C w E Q) := by
  have hc (i : I) (t : S) : Continuous (fun p : Args I S => delta C p.1 p.2.2 i t) := by
    by_cases ht : t ∈ C
    · simp only [delta,ht,↓reduceIte]
      exact continuous_const
    simp only [delta,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    hc,fun _ _ => continuous_const,?_⟩
  · intro i t
    by_cases hi : i ∈ members D η C w
    · simp only [rise,hi,↓reduceIte,Scheme.delta]
      fun_prop
    simpa only [rise,hi,↓reduceIte] using hc i t
  intro i j
  exact (continuous_apply j).comp ((continuous_weights hQ i (seedWeights Q w)).comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))

omit [Fintype I] [Fintype S] in
theorem weights_seed (Q : (I → ℝ) → ℝ) (w : I → ℝ) (i : I) :
    weights Q w i (seedWeights Q w) = seedWeights Q w := by
  funext j
  by_cases h : j = i
  · subst j
    exact weights_self _ _ _ _
  simp [weights,h]

theorem rise_game (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (E u : S → I → ℝ) (Q : (I → ℝ) → ℝ) (hr : 0 < r) :
    (rise D η C w E Q (w,fun _ => w,u)).game r hr = (scheme D η C w u Q 1).game r hr := by
  have hel : (rise D η C w E Q (w,fun _ => w,u)).low = (scheme D η C w u Q 1).low := by
    funext i t
    by_cases hi : i ∈ members D η C w <;>
      simp only [rise,scheme,hi,↓reduceIte,interp_one,Scheme.delta,Data.lo]
  unfold Scheme.game
  rw [hel]
  simp only [Scheme.price,rise,scheme,weights_seed]
  rfl

/-- Conditions for the uniform cutoff. The frozen points are equal
to the birth point and all other points have height at least the birth
level. The contacts need not be continuous functions of the level. -/
structure Moving (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (C : Finset S) (w : I → ℝ) (E : S → I → ℝ) (g : ℝ)
    (α : I → ℝ) (y : I → I → ℝ) (v : S → I → ℝ) : Prop where
  input : D.Inputs η v
  limit : v ≤ E
  gap : SeedGap G D η V C w v b g
  le : α ≤ w
  lower : ∀ s ∈ C, D.lo η s ≤ α
  strict : ∀ i, i ∉ members D η C w → ∀ s ∈ C, D.lo η s i < α i
  frozen : ∀ i ∈ members D η C w, y i = w
  above : ∀ i, α ≤ y i
  owner : ∀ i, y i i = α i
  share : ∀ i, i ∉ members D η C w → SharedContact D η c V C (y i)
  face : ∀ i, i ∉ members D η C w → ∀ s ∈ C, Facing (V s) (D.lo η s) (G.high s) i (y i)
  height : ∀ i, i ∉ members D η C w → ∀ s ∈ C, b ≤ V s (y i)

theorem moving_base (B : Block D η c V H C b w u) (hle : u ≤ E)
    (gap : SeedGap G D η V C w u b g) :
    Moving D η c V b C w E g w (fun _ => w) u := by
  have hs (i : I) (hi : i ∉ members D η C w) (s : S) (h : s ∈ C) :
      D.lo η s i < w i := lt_of_le_of_ne ((B.bounds h).1 i)
    (fun e => hi ((mem_iff B h i).mpr e.symm))
  refine ⟨B.inputs,hle,gap,le_rfl,fun _ h => (B.bounds h).1,hs,
    fun _ _ => rfl,fun _ => le_rfl,fun _ => rfl,fun _ _ => B.region.contact,?_,
    fun _ _ s h => (B.level s (B.sub h)).ge⟩
  intro i hi s h
  have stat := B.stat s (B.sub h)
  exact ⟨B.bounds h,stat.down (hs i hi s h),fun _ _ hh => stat.up hh,fun _ hh => stat.down hh⟩

namespace Moving
variable (h : Moving D η c V b C w E g α y v)
include h

theorem fixed (i : I) (hi : i ∈ members D η C w) : α i = w i := by
  rw [← h.owner i,h.frozen i hi]

theorem tight (B : Block D η c V H C b w u)
    (i : I) (hi : i ∈ members D η C w) (s : S) (hs : s ∈ C) :
    α i = D.lo η s i := (h.fixed i hi).trans ((mem_iff B hs i).mp hi)

theorem correct (B : Block D η c V H C b w u) (Q : (I → ℝ) → ℝ) :
    (rise D η C w E Q (α,y,v)).Correct D.m η α C := by
  have hl (i : I) (t : S) : Scheme.delta D.m η α i t ≤ delta C α v i t := by
    unfold delta
    split
    · exact sub_nonpos.mpr (h.lower t ‹_› i)
    exact sub_le_sub ((h.input.box B.land.small.1.le t i).1) le_rfl
  refine ⟨?_,?_,fun _ _ => ⟨le_rfl,le_rfl⟩,?_,?_⟩
  · intro i hi t ht
    have eq := h.tight B i hi t ht
    unfold Data.lo at eq
    linarith only [eq]
  · intro i t ht
    by_cases hi : i ∈ members D η C w
    · simp only [rise,hi,↓reduceIte,Scheme.delta,delta,ht,outside]
      exact ⟨sub_eq_zero.mpr (h.tight B i hi t ht).symm,trivial,trivial⟩
    simp [rise,delta,hi,ht,outside]
  · intro i t
    rw [show D.m t i - (α i + η) = Scheme.delta D.m η α i t by unfold Scheme.delta; ring]
    by_cases hi : i ∈ members D η C w
    · simpa only [rise,hi,↓reduceIte] using And.intro
        (le_refl (Scheme.delta D.m η α i t)) (hl i t)
    simpa only [rise,hi,↓reduceIte] using And.intro (hl i t) (le_refl (delta C α v i t))
  intro i hi t
  have le : delta C α v i t ≤ delta C w E i t := by
    unfold delta
    split
    · exact le_rfl
    exact sub_le_sub (h.limit t i) (h.fixed i hi).ge
  have low : (rise D η C w E Q (α,y,v)).low i t ≤ delta C α v i t := by
    simp only [rise,ite_eq_left (show i ∈ members D η C w from hi)]
    exact hl i t
  exact ⟨le,low.trans le,le_rfl⟩

theorem free_row {i : I} (hi : i ∉ members D η C w) (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).row i =
      weights (V s) (y i) i (seedWeights (V s₀) w) :=
  weights_congr ((h.share i hi).agree s hs s₀ hs₀) i _

theorem frozen_row (B : Block D η c V H C b w u)
    {i : I} (hi : i ∈ members D η C w) (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).row i = seedWeights (V s) w := by
  simp only [rise,h.frozen i hi,weights_seed]
  exact same_seed B hs₀ hs

theorem support_rows (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Supported := by
  intro i hi k
  have hz : seedWeights (V s₀) w i = 0 := by_contra (fun hn => hi (support B hs₀ i hn))
  by_cases hk : k ∈ members D η C w
  · rw [h.frozen_row B hk hs₀ hs₀,hz]
  rw [h.free_row hk hs₀ hs₀]
  by_cases he : i = k
  · subst k
    rw [weights_self,hz]
  exact (h.face k hk s₀ hs₀).weight_zero he
    ((h.strict i hi s₀ hs₀).trans_le (h.above k i)) _

theorem rates (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Rates G D.m η α C g := by
  let L := rise D η C w E (V s₀) (α,y,v)
  have hc := h.correct B (V s₀)
  intro k s hs x hx d zero
  have he : L.changed k k = delta C α v k := Function.update_self _ _ _
  have hz (i : I) (hi : i ≠ k) (t : S) (ht : t ∈ C) : L.changed k i t = 0 := by
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.vanish i t ht).1
  have hf (i : I) (hi : i ≠ k) (t : S) (ht : t ∉ C) : L.changed k i t ≤ v t i - α i := by
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.floor i t).2.trans_eq (by simp [rise,delta,ht])
  change ∑ i, (rise D η C w E (V s₀) (α,y,v)).row k i *
    (G.response x k d).mean (L.changed k i) ≤ _
  by_cases hk : k ∈ members D η C w
  · rw [h.frozen_row B hk hs₀ hs]
    refine B.region.contact.seed_owner_bound (k := k) (d := d) (f := L.changed k)
      hs h.input h.le (h.lower s hs) (B.stat s (B.sub hs)) (h.fixed _ hk).symm he
      (fun i hi _ => hz i hi) (fun i hi _ => hf i hi) hx ?_ ?_
    · rw [he]
      exact zero
    rw [B.level s (B.sub hs)]
    exact h.gap
  rw [h.free_row hk hs₀ hs]
  refine le_trans ((h.share k hk).owner_raw (k := k) (d := d) (f := L.changed k)
    (seed := seedWeights (V s₀) w) hs h.input (h.above k) (h.lower s hs)
    (h.face k hk s hs) (h.owner k) he (fun i hi _ => hz i hi)
    (fun i hi _ => hf i hi) hx ?_) ?_
  · rw [he]
    exact zero
  refine le_trans ?_ ((h.gap α h.le s hs x hx).1 k d)
  apply Law.mono
  intro t
  split
  · exact le_rfl
  exact sub_le_sub le_rfl (h.height k hk s hs)

theorem ready (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (hE : D.Inputs η E) (gE : SeedGap G D η V C w E b g) :
    (rise D η C w E (V s₀) (α,y,v)).Ready G D.m η α C g :=
  ⟨h.correct B _,h.support_rows B hs₀,(valid B hs₀ hE hg gE).weaken h.le,
    h.rates B hs₀,hg⟩

end Moving
#print axioms rise_game
#print axioms Moving.ready
end UE.Game.Nested.Birth
