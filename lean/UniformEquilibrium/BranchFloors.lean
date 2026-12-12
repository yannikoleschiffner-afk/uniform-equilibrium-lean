import UniformEquilibrium.BranchRegular

/-! Regularity of a whole family of tuples. Strict components increase
to the upper endpoint, where a new floor can be touched in the closure. -/
noncomputable section
namespace UE.Game.Regular
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}
variable (R : Regular D η c V a b U W)

def Common (C : Finset S) (r : ℝ) (α : I → ℝ) : Prop :=
  ∀ s ∈ C, Minima (R.levels r s) α ∧ ∀ t ∈ C, R.levels r s = R.levels r t

def Floors (D : G.Data) (η : ℝ) (C : Finset S) (α : I → ℝ) : Prop :=
  ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i

def coord (s : S) (r : ℝ) : I → ℝ :=
  if h : ∃ α, Minima (R.levels r s) α then h.choose else 0

include R

theorem minima (hs : ¬ G.Statewise s) (hr : a ≤ r) :
    Minima (R.levels r s) (R.coord s r) := by
  have h := part_minima ((R.tuple hr s).2 hs)
  rw [coord,dite_eq_left h]
  exact h.choose_spec

theorem coord_eq (hs : ¬ G.Statewise s) (hr : a ≤ r) (hm : Minima (R.levels r s) α) :
    R.coord s r = α := (R.minima hs hr).unique hm

theorem coord_mono (hs : ¬ G.Statewise s) (hr : a ≤ r) (hq : r ≤ q) :
    R.coord s q ≤ R.coord s r :=
  (R.minima hs (hr.trans hq)).le (R.minima hs hr) (R.mono hr hq s)

theorem approach_left (hs : ¬ G.Statewise s) (hr : a < r) :
    Approaches (fun q => R.levels q s) (𝓝[<] r) (R.levels r s) := by
  refine approaches_below (R.land.potential.smooth s).continuous ((R.tuple hr.le s).2 hs)
    tendsto_id (R.pick_mem s hr.le) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with q hq
  exact ⟨(R.tuple (le_of_lt hq) s).2 hs,R.pick_mem s (le_of_lt hq)⟩

theorem approach_right (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b) :
    Approaches (fun q => R.levels q s) (𝓝[>] r) (R.levels r s) := by
  have h : Approaches (fun q => R.levels q s) (𝓝[>] r) (closure (R.levels r s)) := by
    refine approaches_above (R.land.potential.smooth s).continuous (R.closure_part hr hs)
      (R.land.generic.finite_through R.land.potential.smooth s r) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h₁ := hr.1.trans (le_of_lt hq)
    exact ⟨(R.tuple h₁ s).2 hs,_,subset_closure (R.pick_mem s hr.1),R.pick_mem s h₁⟩
  exact ⟨fun T ho hu => h.outer T ho (by rwa [closure_closure]),
    fun y hy => h.inner y (subset_closure hy)⟩

theorem tendsto_minima_left (hs : ¬ G.Statewise s) (hr : a < r)
    (hm : Minima (R.levels r s) α) : Tendsto (R.coord s) (𝓝[<] r) (𝓝 α) := by
  apply (R.approach_left hs hr).minima hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with q hq
  exact R.minima hs (le_of_lt hq)

theorem tendsto_minima_right (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : Minima (R.levels r s) α) : Tendsto (R.coord s) (𝓝[>] r) (𝓝 α) := by
  apply (R.approach_right hs hr).minima hm
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact R.minima hs (hr.1.trans (le_of_lt hq))

theorem floor_eq (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : Minima (R.levels a s) α) (hn : Minima (R.levels r s) β) (i : I) :
    α i = D.lo η s i ↔ β i = D.lo η s i := by
  rcases hr.1.eq_or_lt with he | h
  · subst r
    rw [hm.unique hn]
  exact R.land.generic.minima_floor_iff R.land.potential.smooth h
    (fun q hq => R.gap q ⟨hq.1,hq.2.trans_lt hr.2⟩)
    ((R.tuple le_rfl s).2 hs) ((R.tuple h.le s).2 hs) (R.mono le_rfl h.le s) hm hn i

theorem uniform_floors (hs : ∀ s ∈ C, ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : R.Common C a α) (hf : Floors D η C α) (hn : R.Common C r β) :
    Floors D η C β := by
  intro s hsc i he t htc
  have hs' := (R.floor_eq (hs s hsc) hr (hm s hsc).1 (hn s hsc).1 i).mpr he
  exact (R.floor_eq (hs t htc) hr (hm t htc).1 (hn t htc).1 i).mp (hf s hsc i hs' t htc)

theorem strict_top (hs : ¬ G.Statewise s) (hm : Minima (U s) α) (hn : Minima (W s) β)
    {i : I} (hi : D.lo η s i < α i) : ∀ z ∈ W s, β i < z i := by
  by_cases hh : β i = D.lo η s i
  · intro z hz
    refine hh.trans_lt (lt_of_le_of_ne ((part_subset ((R.upper s).2 hs) hz).1.1 i) ?_)
    intro eq
    obtain ⟨y,hy,hy'⟩ := (R.land.generic.floor_iff R.land.potential.smooth R.lt R.gap
      ((R.lower s).2 hs) ((R.upper s).2 hs) (R.sub s) i).mpr ⟨z,hz,eq.symm⟩
    exact hi.not_ge ((hm.lower y (subset_closure hy) i).trans_eq hy')
  exact hn.strict (R.land.potential.smooth s).continuous ((R.upper s).2 hs)
    (lt_of_le_of_ne ((hn.bounds ((part_subset ((R.upper s).2 hs)).trans inter_subset_left)).1 i)
      (Ne.symm hh))

theorem common_next (hr : r ∈ Ico a b) (hm : R.Common C r α)
    (hf : Floors D η C α) (hreg : Region D η c V C α) (hs : s ∈ C) :
    ∀ᶠ q in 𝓝[>] r, R.Common C q (R.coord s q) := by
  let L := closure (R.levels r s)
  have hl : ∀ t ∈ C, L ∈ parts (through (V t) (D.lo η t) (G.high t) r) := by
    intro t ht
    unfold L
    rw [(hm s hs).2 t ht]
    exact R.closure_part hr (hreg.unsolved t ht)
  have he := hreg.upper_common hl (hm s hs).1.closure_eq hf
  filter_upwards [self_mem_nhdsWithin,he] with q hq hq'
  have ha := hr.1.trans (le_of_lt hq)
  have hx (t : S) (ht : t ∈ C) : (L ∩ R.levels q t).Nonempty := by
    unfold L
    rw [(hm s hs).2 t ht]
    exact ⟨_,subset_closure (R.pick_mem t hr.1),R.pick_mem t ha⟩
  have eq (t : S) (ht : t ∈ C) : R.levels q t = R.levels q s :=
    hq' t ht s hs _ ((R.tuple ha t).2 (hreg.unsolved t ht))
      _ ((R.tuple ha s).2 (hreg.unsolved s hs)) (hx t ht) (hx s hs)
  intro t ht
  exact ⟨(eq t ht).symm ▸ R.minima (hreg.unsolved s hs) ha,
    fun v hv => (eq t ht).trans (eq v hv).symm⟩

/-- At the terminal height the strict components are increasing unions
of the earlier ones. This includes the case of a merger. -/
theorem common_limit (hs : ∀ s ∈ C, ¬ G.Statewise s) (hr : a < r)
    (h : ∀ᶠ q in 𝓝[<] r, ∃ β, R.Common C q β) (ht : t ∈ C) :
    R.Common C r (R.coord t r) := by
  have sub (j : S) (hj : j ∈ C) (k : S) (hk : k ∈ C) : R.levels r j ⊆ R.levels r k := by
    intro y hy
    obtain ⟨q,hq,⟨β,hβ⟩,hy'⟩ := ((show ∀ᶠ q in 𝓝[<] r, q ∈ Ioo a r from
      Ioo_mem_nhdsLT hr).and (h.and ((R.approach_left (hs j hj) hr).inner y hy))).exists
    rw [(hβ j hj).2 k hk] at hy'
    exact R.mono hq.1.le hq.2.le k hy'
  have eq (j : S) (hj : j ∈ C) : R.levels r j = R.levels r t :=
    Set.Subset.antisymm (sub _ hj _ ht) (sub _ ht _ hj)
  intro j hj
  exact ⟨(eq j hj).symm ▸ R.minima (hs t ht) hr.le,
    fun k hk => (eq j hj).trans (eq k hk).symm⟩

#print axioms uniform_floors
#print axioms strict_top
#print axioms common_next
#print axioms common_limit
end UE.Game.Regular
