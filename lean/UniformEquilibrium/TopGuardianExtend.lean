import UniformEquilibrium.TopGuardianRetain

/-! When a class shrinks, assign labels near the old coordinate
minimum at newly exterior states. A uniform margin for the old
tests absorbs their total contribution, independently of the product. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}
variable {i : I} {d : A s i}

/-- Only an upper approximation to the old infimum is required at a
newly exterior state. The original component can be enlarged freely. -/
theorem extend_test {K : Set (Mix A s)} (hc : IsCompact K) (hn : K.Nonempty)
    (sub : B ⊆ C) (active : ∀ t ∈ C, ¬ G.Statewise t)
    (test : ∀ x ∈ K, ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0)
    (near : ∀ t ∈ C, ∀ e : ℝ, 0 < e →
      ∃ z ∈ U t, z i < α i + e ∧ z ∈ interior (D.box η t)) :
    ∃ v, Exterior D η U B v ∧ ∀ x ∈ K, excess G B α v x i d < 0 := by
  obtain ⟨u,hu,r,hr,h⟩ := uniform hc hn d test
  obtain ⟨w,hw⟩ : ∃ w : S → I → ℝ, ∀ t ∈ C,
      w t ∈ U t ∧ w t i < α i + r/2 ∧ w t ∈ interior (D.box η t) := by
    choose! w h1 h2 h3 using fun t ht => near t ht (r/2) (half_pos hr)
    exact ⟨w,fun t ht => ⟨h1 t ht,h2 t ht,h3 t ht⟩⟩
  let v (t : S) := if t ∈ C then w t else u t
  refine ⟨v,?_,?_⟩
  · intro t _
    by_cases ht : t ∈ C
    · simp only [v,ht,↓reduceIte]
      refine ⟨?_,fun _ => ⟨(hw t ht).1,(hw t ht).2.2⟩⟩
      intro hs
      exact (active t ht hs).elim
    simp only [v,ht,↓reduceIte]
    exact hu t ht
  intro x hx
  have cmp : excess G B α v x i d ≤ excess G C α u x i d + r/2 := by
    unfold excess
    rw [← Law.const (transition G (Function.update x i (Discounted.pure d))) (r/2),
      ← Law.add]
    refine Law.mono _ fun t => ?_
    by_cases ht : t ∈ B
    · simp [ht,sub ht,(half_pos hr).le]
    by_cases ht' : t ∈ C
    · simp only [ht,ht',↓reduceIte,v,zero_add]
      linarith only [(hw t ht').2.1]
    simp [v,ht,ht',(half_pos hr).le]
  linarith only [cmp,h x hx,hr]

theorem near_test {K : Set (Mix A s)} (hc : IsCompact K) (u : S → I → ℝ)
    (h : ∀ x ∈ K, excess G B α u x i d < 0) :
    ∀ᶠ β in 𝓝 α, ∀ x ∈ K, excess G B β u x i d < 0 := by
  let P (β : I → ℝ) (x : Mix A s) := excess G B β u x i d < 0
  refine hc.eventually_forall_of_forall_eventually (P := P) ?_
  intro x hx
  exact ((excess_cont G B u i d).tendsto (α,x)).eventually (gt_mem_nhds (h x hx))

/-- Both a strict lower component and the closed union of two incoming
components have this property. Only members need approximation. -/
structure LowerSets (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) : Prop where
  ne : ∀ s ∈ C, (U s).Nonempty
  height : ∀ s ∈ C, closure (U s) ⊆ through (V s) (D.lo η s) (G.high s) a
  approx : ∀ i, ∀ t ∈ C, ∀ e : ℝ, 0 < e →
      ∃ z ∈ U t, z i < α i + e ∧ z ∈ interior (D.box η t)

theorem Arrival.lower (P : Arrival D η U α C J) (land : Landscape D η c V)
    (tu : D.Tuple η V a U) : LowerSets D η V a U α C :=
  ⟨fun s hs => part_nonempty ((tu s).2 (P.active s hs)),
    fun s hs => part_closure_subset (land.potential.smooth s).continuous
      ((tu s).2 (P.active s hs)),
    fun i t ht _ he => land.approx_label ((tu t).2 (P.active t ht))
      (P.minima t ht) (lt_add_of_pos_right (α i) he)⟩

theorem Arrival.old_near (P : Arrival D η U α C J)
    (tu : LowerSets D η V a U α C) (sub : B ⊆ C) :
    ∀ᶠ β in 𝓝 α, ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i →
      ∃ u, Exterior D η U B u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
        excess G B β u x i d < 0 := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun M => eventually_all.mpr fun hM =>
    eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
  let K := {x | Allowed G D.m (ceiling α η) s M x}
  obtain ⟨u,hu,h⟩ := extend_test (K := K) allowed_compact (P.prepared s hs M hM) sub
    P.active (fun x hx => P.tests s hs M hM x hx i d hd) (tu.approx i)
  exact (near_test allowed_compact u h).mono fun _ hh => ⟨u,hu,hh⟩

#print axioms Arrival.old_near
end UE.Game.Guardian
