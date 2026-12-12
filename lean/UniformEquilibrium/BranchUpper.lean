import UniformEquilibrium.BranchShared

/-! Upper continuation after pruning the member set. -/
noncomputable section
namespace UE.Game
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {x α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Set (I → ℝ)}

theorem Region.upper_shared {B : Finset S} (R : Region D η c V C α) (hB : B ⊆ C)
    (hl : ∀ s ∈ B, L ∈ parts (through (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α)
    (hf : ∀ s ∈ B, ∀ i, α i = D.lo η s i → ∀ t ∈ B, α i = D.lo η t i) :
    ∀ᶠ r in 𝓝[>] b, ∀ s ∈ B, ∀ t ∈ B,
      ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ∀ Y ∈ parts (below (V t) (D.lo η t) (G.high t) r),
      (L ∩ X).Nonempty → (L ∩ Y).Nonempty → X = Y := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
  have h₁ := R.upper_inclusion (hB hs) (hB ht) (hl s hs) hm (fun i h => hf t ht i h s hs)
  have h₂ := R.upper_inclusion (hB ht) (hB hs) (hl t ht) hm (fun i h => hf s hs i h t ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with r hr hr₁ hr₂ X hX Y hY hx hy
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hw'⟩ := hy
  have hzY := part_grow (through_below hr) (hl t ht) hY hw hw' hz
  refine Set.Subset.antisymm ?_ ?_
  · rw [part_eq hY hzY]
    exact (part_preconnected hX).subset_connectedComponentIn hz'
      (hr₁ X hX ⟨z,hz,hz'⟩)
  rw [part_eq hX hz']
  exact (part_preconnected hY).subset_connectedComponentIn hzY
    (hr₂ Y hY ⟨z,hz,hzY⟩)


theorem Landscape.upper_near (P : Landscape D η c V)
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α)
    {Q : Set (I → ℝ)} (hQ : Q ∈ 𝓝 α) :
    ∀ᶠ r in 𝓝[>] b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β → β ∈ Q := by
  obtain ⟨z,hz⟩ := part_nonempty hl
  let U r := connectedComponentIn (below (V s) (D.lo η s) (G.high s) r) z
  have he (r : ℝ) (hr : b < r) :
      U r ∈ parts (below (V s) (D.lo η s) (G.high s) r) ∧ (L ∩ U r).Nonempty := by
    have hz' := through_below hr (part_subset hl hz)
    exact ⟨⟨z,hz',rfl⟩,z,hz,mem_connectedComponentIn hz'⟩
  have ha : Approaches U (𝓝[>] b) L := by
    refine approaches_above (P.potential.smooth s).continuous hl
      (P.generic.finite_through P.potential.smooth s b) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact he r hr
  choose! β hβ using fun r hr => part_minima (he r hr).1
  have hm' : ∀ᶠ r in 𝓝[>] b, Minima (U r) (β r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hβ r hr
  filter_upwards [self_mem_nhdsWithin,(ha.minima hm hm').eventually hQ]
    with r hr h X hX hL γ hγ
  obtain ⟨w,hw,hw'⟩ := hL
  have hsub := part_grow (through_below hr) hl hX hw hw'
  have eq : X = U r := part_eq hX (hsub hz)
  subst X
  rw [hγ.unique (hβ r hr)]
  exact h

#print axioms Region.upper_shared
#print axioms Landscape.upper_near
end UE.Game
