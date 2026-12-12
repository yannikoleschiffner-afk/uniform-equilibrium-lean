import UniformEquilibrium.NestedContact
import UniformEquilibrium.MorseApproach

/-! Simultaneous owner sites for the free rows of a scheme. The points
in the frozen rows are unused and normalized to zero. Independent choices
of current minimizing labels have a common cluster filter, including at a
closed component. -/
noncomputable section
namespace UE.Game.Nested
open Filter Topology Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Scheme I S}
    {U : S → Set (I → ℝ)}

structure Sites (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (L : Scheme I S)
    (y : I → I → ℝ) : Prop where
  point : ∀ i, i ∉ L.book.members → ∀ t ∈ C, y i ∈ closure (U t)
  facing : ∀ i, i ∉ L.book.members → ∀ t ∈ C,
    Facing (V t) (D.lo η t) (G.high t) i (y i)
  height : ∀ i, i ∉ L.book.members → ∀ t ∈ C, V t (y i) = b
  owner : ∀ i, i ∉ L.book.members → y i i = α i
  zero : ∀ k, k ∉ L.book.members → ∀ i, i ∉ L.book.members → ∀ t ∈ C,
    weights (V t) (y k) k L.book.seed i = 0
  frozen : ∀ i ∈ L.book.members, y i = 0

theorem sites_exists (land : Landscape D η c V) (tu : D.Tuple η V b U)
    (hne : C.Nonempty) (live : ∀ s ∈ C, ¬ G.Statewise s)
    (hm : ∀ s ∈ C, Minima (U s) α)
    (same : ∀ s ∈ C, ∀ t ∈ C, U s = U t)
    (cov : L.Covered D.m η α C) (sup : L.Supported) :
    ∃ y, Sites D η V b U α C L y := by
  obtain ⟨s₀,hs₀⟩ := hne
  choose x hx xown using (hm s₀ hs₀).attain
  let y (i : I) := if i ∈ L.book.members then (0 : I → ℝ) else x i
  have point (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      y i ∈ closure (U s) := by
    rw [same s hs s₀ hs₀]
    simpa only [y,hi,↓reduceIte] using hx i
  have own (i : I) (hi : i ∉ L.book.members) : y i i = α i := by
    simpa only [y,hi,↓reduceIte] using xown i
  have strict (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      D.lo η s i < α i := by
    unfold Data.lo
    linarith only [cov i hi s hs]
  have facts (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      Facing (V s) (D.lo η s) (G.high s) i (y i) ∧ V s (y i) = b := by
    have hc := (tu s).2 (live s hs)
    have sm := land.potential.smooth s
    have low (z : I → ℝ) (hz : z ∈ U s) : y i i < z i :=
      (own i hi).trans_lt ((hm s hs).strict sm.continuous hc (strict i hi s hs) z hz)
    exact ⟨facing sm hc (point i hi s hs) low,
      contact_height sm.continuous hc (point i hi s hs) low⟩
  refine ⟨y,point,fun i hi s hs => (facts i hi s hs).1,
    fun i hi s hs => (facts i hi s hs).2,own,?_,fun i hi => ite_eq_left hi⟩
  intro k hk i hi s hs
  by_cases he : i = k
  · subst i
    rw [weights_self,sup.inactive hk]
  exact (facts k hk s hs).1.weight_zero he
    ((strict i hi s hs).trans_le ((hm s hs).lower _ (point k hk s hs) i)) _

theorem sites_limit {T : Type*} {f : Filter T} [NeBot f] {r : T → ℝ} {β : T → I → ℝ}
    {W : T → S → Set (I → ℝ)} {y : T → I → I → ℝ}
    (land : Landscape D η c V) (hne : C.Nonempty) (_live : ∀ s ∈ C, ¬ G.Statewise s)
    (hm : ∀ s ∈ C, Minima (U s) α)
    (_same : ∀ s ∈ C, ∀ t ∈ C, U s = U t) (_sup : L.Supported)
    (h : ∀ s ∈ C, Approaches (fun n => W n s) f (U s)) (hr : Tendsto r f (𝓝 b))
    (_tu' : ∀ᶠ n in f, D.Tuple η V (r n) (W n))
    (hm' : ∀ᶠ n in f, ∀ s ∈ C, Minima (W n s) (β n))
    (_same' : ∀ᶠ n in f, ∀ s ∈ C, ∀ t ∈ C, W n s = W n t)
    (pts : ∀ᶠ n in f, Sites D η V (r n) (W n) (β n) C L (y n))
    (_cov : ∀ᶠ n in f, L.Covered D.m η (β n) C) :
    ∃ g ≤ f, NeBot g ∧ ∃ z, Tendsto y g (𝓝 z) ∧ Sites D η V b U α C L z := by
  obtain ⟨s₀,hs₀⟩ := hne
  let R := Set.univ.pi (fun _ : I => insert (0 : I → ℝ) (Set.Icc (D.lo η s₀) (G.high s₀)))
  have compact : IsCompact R := isCompact_univ_pi (fun _ => isCompact_Icc.insert _)
  have bd : ∀ᶠ n in f, y n ∈ R := by
    filter_upwards [pts] with n hn i _
    by_cases hi : i ∈ L.book.members
    · exact Or.inl (hn.frozen i hi)
    exact Or.inr (hn.facing i hi s₀ hs₀).box
  obtain ⟨z,_,hz⟩ := compact.exists_mapClusterPt_of_frequently bd.frequently
  obtain ⟨g,hg,tz⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have tm := ((h s₀ hs₀).minima (hm s₀ hs₀) (hm'.mono fun _ m => m _ hs₀)).mono_left hg
  have pp := pts.filter_mono hg
  have ti := tendsto_pi_nhds.mp tz
  refine ⟨g,hg,inferInstance,z,tz,?_,?_,?_,?_,?_,?_⟩
  · intro i hi s hs
    exact ((h s hs).mono hg).limit_mem (ti i) (pp.mono fun _ p => p.point i hi s hs)
  · intro i hi s hs
    exact facing_limit (land.potential.smooth s) (ti i) (pp.mono fun _ p => p.facing i hi s hs)
  · intro i hi s hs
    exact tendsto_nhds_unique (((land.potential.smooth s).continuous.tendsto _).comp (ti i))
      ((hr.mono_left hg).congr' (pp.mono fun _ p => (p.height i hi s hs).symm))
  · intro i hi
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp (ti i) i)
      ((tendsto_pi_nhds.mp tm i).congr' (pp.mono fun _ p => (p.owner i hi).symm))
  · intro k hk i hi s hs
    have ct := (continuous_apply i).comp
      (continuous_weights (land.potential.smooth s) k L.book.seed)
    exact tendsto_nhds_unique ((ct.tendsto _).comp (ti k))
      (tendsto_const_nhds.congr' (pp.mono fun _ p => (p.zero k hk i hi s hs).symm))
  intro i hi
  exact tendsto_nhds_unique (ti i) (tendsto_const_nhds.congr'
    (pp.mono fun _ p => (p.frozen i hi).symm))

#print axioms sites_exists
#print axioms sites_limit
end UE.Game.Nested
