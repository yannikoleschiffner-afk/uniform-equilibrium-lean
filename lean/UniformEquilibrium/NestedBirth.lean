import UniformEquilibrium.NestedBirthIndex

/-! A common cutoff near the initial input. Pick one upper envelope
inside the potential gap neighborhood. Its exit estimates remain valid
for every nearby smaller increment with the same seed. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v y : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem family_input (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (F : (I → ℝ) → ℝ) (z : ℝ) :
    Scheme.Family (fun v => scheme D η C w v F z) := by
  have hc (i : I) (t : S) : Continuous (fun v => delta C w v i t) := by
    by_cases ht : t ∈ C
    · simp only [delta,ht,↓reduceIte]
      exact continuous_const
    simp only [delta,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    hc,fun _ _ => continuous_const,fun _ _ => continuous_const⟩
  intro i t
  by_cases hi : i ∈ members D η C w
  · simp only [scheme,hi,↓reduceIte,interp]
    exact (continuous_const.mul (hc i t)).add continuous_const
  simpa only [scheme,hi,↓reduceIte] using hc i t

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

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem delta_mono (h : v ≤ y) (i : I) (t : S) : delta C w v i t ≤ delta C w y i t := by
  unfold delta
  split
  · exact le_rfl
  exact sub_le_sub (h t i) le_rfl

theorem envelope_tests (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C)
    (hy : D.Inputs η y) (hg : 0 < g) (gap : SeedGap G D η V C w y b g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ v ≤ y, D.Inputs η v →
      SeedGap G D η V C w v b g → ∀ s ∈ C,
      ((scheme D η C w v (V s₀) 1).game r hr).Tested G C s := by
  let L := fun v => scheme D η C w v (V s₀) 1
  obtain ⟨M,hM,hb⟩ := (L y).bounded
  have av : (L y).book.Valid G D.m η w C := valid B hs₀ hy hg gap
  filter_upwards [Scheme.common_tests av hg hM] with r tests hr v hle hv gv s hs
  have ok : (L v).Ready G D.m η w C g :=
    ready B hs₀ hv (Set.right_mem_Icc.mpr zero_le_one) hg gv
  have bd : (L v).Bounded M := fun i t => (delta_mono hle i t).trans (hb i t)
  let F : Scheme I S := { L v with
    book := (L y).book
    seed_nonneg := (L y).seed_nonneg
    diagonal := fun _ => rfl }
  have corr : F.Correct D.m η w C := by
    refine ⟨ok.tight,ok.vanish,ok.ray,ok.floor,fun i hi t => ?_⟩
    exact ⟨delta_mono hle i t,(ok.floor i t).2.trans (delta_mono hle i t),le_rfl⟩
  have hi : F.High G D.m η w C g M := ok.rates.high ok.toCorrect ok.sup bd
  exact tests hr F rfl w le_rfl corr hi s hs

variable [∀ s i, Nonempty (A s i)]
variable {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem carries_near (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g) :
    ∀ᶠ v in 𝓝 u, D.Inputs η v → (scheme D η C w v (V s₀) 1).Carries G C s (n s) := by
  obtain ⟨y,hy,gy,near⟩ := envelope h.1.inputs gap
  let Z := {v | v ≤ y ∧ D.Inputs η v ∧ SeedGap G D η V C w v b g}
  have hu : u ∈ Z :=
    ⟨near.self_of_nhds h.1.inputs,h.1.inputs,gap.self_of_nhds⟩
  have tests := envelope_tests h.1 hs₀ hy hg gy
  have hn := Scheme.nearby (β := fun _ => w) (D := D) (η := η)
    (family_input D η C w (V s₀) 1) hs Z hu
    (fun v hv => correct h.1 hv.2.1 (Set.right_mem_Icc.mpr zero_le_one) (V s₀))
    (tests.mono fun r hr hr' v hv => hr hr' v hv.1 hv.2.1 hv.2.2 s hs)
  filter_upwards [near,gap,hn] with v h₁ h₂ h₃ hv
  exact (h₃ ⟨h₁ hv,hv,h₂⟩ (n s)).mpr (carries_one h hs hs₀ hg gap.self_of_nhds)

#print axioms carries_near
end UE.Game.Nested.Birth

namespace UE.Game.Phase.Birth
open Filter Topology Nested Nested.Birth SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

/-- The seed cutoff and the gap are uniform under small admissible
changes of all exterior inputs. The values of the input on the birth
set can be replaced by w without changing any seed increment. -/
theorem start_near (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v →
      (scheme D η C w v (V s₀) 1).Ready G D.m η w C g ∧
      (∀ s ∈ C, (scheme D η C w v (V s₀) 1).Carries G C s (n s)) ∧
      SeedGap G D η V C w v b g := by
  obtain ⟨g,hg,gap⟩ := h.1.seed_gap
  have carry : ∀ᶠ v in 𝓝 u, ∀ s ∈ C, D.Inputs η v →
      (scheme D η C w v (V s₀) 1).Carries G C s (n s) :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs => carries_near h hs hs₀ hg gap
  refine ⟨g,hg,?_⟩
  filter_upwards [gap,carry] with v hv hcarry hinput
  exact ⟨ready h.1 hs₀ hinput (Set.right_mem_Icc.mpr zero_le_one) hg hv,
    fun s hs => hcarry s hs hinput,hv⟩

theorem start (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v → (∀ t ∈ C, v t = w) →
      (scheme D η C w v (V s₀) 1).Ready G D.m η w C g ∧
      (∀ s ∈ C, (scheme D η C w v (V s₀) 1).Carries G C s (n s)) ∧
      SeedGap G D η V C w v b g := by
  obtain ⟨g,hg,near⟩ := h.start_near hs₀
  exact ⟨g,hg,near.mono (fun _ hv hi _ => hv hi)⟩

#print axioms start
end UE.Game.Phase.Birth
