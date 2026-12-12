import UniformEquilibrium.NestedBirthUpperData

/-! First fix a positive cutoff shared by every admissible nearby
system. At this cutoff the allocated index is locally constant. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w α : I → ℝ} {u v E : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {y : I → I → ℝ}

theorem Moving.bounded (h : Moving D η c V b C w E g α y v)
    (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Bounded (2 * (G.B+1)) := by
  have ha : α ∈ D.box η s₀ := by
    rw [Data.box_eq]
    exact ⟨h.lower _ hs₀,h.le.trans (B.bounds hs₀).2⟩
  intro i t
  change delta C α v i t ≤ _
  unfold delta
  split
  · linarith only [G.nonneg]
  have hv := (h.input.box B.land.small.1.le t i).2
  have hl := (abs_le.mp (D.box_abs B.land.small.2.le ha i)).1
  linarith only [hv,hl]

variable [∀ s i, Nonempty (A s i)]
variable {U W Y : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem rise_carries (h : F.Birth C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (hE : D.Inputs η E) (gE : SeedGap G D η V C w E b g)
    (hle : u ≤ E) (gap : SeedGap G D η V C w u b g) :
    ∀ᶠ p in 𝓝 ((w,fun _ => w,u) : Args I S), Moving D η c V b C w E g p.1 p.2.1 p.2.2 →
      ∀ s ∈ C, (rise D η C w E (V s₀) p).Carries G C s (n s) := by
  let L := rise D η C w E (V s₀)
  let p₀ : Args I S := (w,fun _ => w,u)
  let Z := {p : Args I S | Moving D η c V b C w E g p.1 p.2.1 p.2.2}
  have base : p₀ ∈ Z := moving_base h.1 hle gap
  have ok (p : Args I S) (hp : p ∈ Z) : (L p).Ready G D.m η p.1 C g :=
    Moving.ready hp h.1 hs₀ hg hE gE
  have test : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ p ∈ Z, ∀ s ∈ C,
      ((L p).game r hr).Tested G C s := by
    have hm : 0 ≤ 2 * (G.B+1) := by linarith only [G.nonneg]
    filter_upwards [Scheme.common_tests (valid h.1 hs₀ hE hg gE) hg hm] with r tests hr p hp
    exact tests hr (L p) rfl p.1 (Moving.le hp) (ok p hp).toCorrect
      ((ok p hp).rates.high (ok p hp).toCorrect (ok p hp).sup (Moving.bounded hp h.1 hs₀))
  have start (s : S) (hs : s ∈ C) : (L p₀).Carries G C s (n s) := by
    filter_upwards [carries_one h hs hs₀ hg gap] with r hr hpos
    dsimp only [L,p₀]
    rw [rise_game]
    exact hr hpos
  have near : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ C, p ∈ Z → (L p).Carries G C s (n s) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs => ?_
    have nh := Scheme.nearby (β := Prod.fst) (D := D) (η := η)
      (rise_family D η C w E (h.1.land.potential.smooth s₀)) hs Z base
      (fun p hp => (ok p hp).toCorrect) (test.mono (fun _ ht hr p hp => ht hr p hp s hs))
    exact nh.mono fun _ hv hp => (hv hp (n s)).mpr (start s hs)
  exact near.mono fun _ hp hm s hs => hp s hs hm

/-- Uniform neighborhoods for the three independently moving inputs. -/
theorem rise_near (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ (E : S → I → ℝ) (g : ℝ) (Q : Set (I → ℝ)) (T : Set (I → I → ℝ))
      (R : Set (S → I → ℝ)), Q ∈ 𝓝 w ∧ T ∈ 𝓝 (fun _ => w) ∧ R ∈ 𝓝 u ∧
      (∀ v ∈ R, D.Inputs η v → v ≤ E ∧ SeedGap G D η V C w v b g) ∧
      ∀ α ∈ Q, ∀ y ∈ T, ∀ v ∈ R, Moving D η c V b C w E g α y v →
        (rise D η C w E (V s₀) (α,y,v)).Ready G D.m η α C g ∧
        ∀ s ∈ C, (rise D η C w E (V s₀) (α,y,v)).Carries G C s (n s) := by
  obtain ⟨g,hg,gap⟩ := h.1.seed_gap
  obtain ⟨E,hE,gE,le⟩ := envelope h.1.inputs gap
  have near := rise_carries h hs₀ hg hE gE (le.self_of_nhds h.1.inputs) gap.self_of_nhds
  rw [nhds_prod_eq,nhds_prod_eq] at near
  obtain ⟨Q,hQ,O,hO,ho⟩ := mem_prod_iff.mp near
  obtain ⟨T,hT,R,hR,hsub⟩ := mem_prod_iff.mp hO
  refine ⟨E,g,Q,T,R ∩ {v | D.Inputs η v → v ≤ E} ∩ {v | SeedGap G D η V C w v b g},
    hQ,hT,inter_mem (inter_mem hR le) gap,fun _ hv hi => ⟨hv.1.2 hi,hv.2⟩,?_⟩
  intro α hα y hy v hv hm
  exact ⟨hm.ready h.1 hs₀ hg hE gE,@ho (α,y,v) ⟨hα,hsub ⟨hy,hv.1.1⟩⟩ hm⟩

#print axioms rise_near
end UE.Game.Nested.Birth
