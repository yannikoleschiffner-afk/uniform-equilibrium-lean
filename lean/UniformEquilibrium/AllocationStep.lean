import UniformEquilibrium.AllocationPhase

noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {z : S → I → ℝ} {M : S → Set (I → ℝ)}

namespace Phase

def window (_F : Phase D η c V a U n w H u W) : Set (S → I → ℝ) :=
  {v | G.StableAt D η U W H u v}

def add (R : Finset S) (M W : S → Set (I → ℝ)) (s : S) := if s ∈ R then M s else W s

structure Step (F : Phase D η c V a U n w H u W) (R : Finset S)
    (z : S → I → ℝ) (M : S → Set (I → ℝ)) : Prop where
  ne : R.Nonempty
  sub : R ⊆ H
  unchanged : ∀ s ∉ R, z s = u s
  near : F.window ∈ 𝓝 z
  choices : ∀ s ∈ R, M s ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
    closure (M s) ⊆ U s ∧ z s ∈ M s ∧ (∀ i, D.lo η s i < z s i)
  stable : ∀ᶠ v in 𝓝 z, D.Inputs η v → (∀ t ∈ R, v t = z t) →
    ∀ s ∈ R, 0 < G.allocation s v (M s)

theorem Step.smaller (r : F.Step R z M) : (H \ R).card < H.card := by
  obtain ⟨s,hs⟩ := r.ne
  exact Finset.card_lt_card ⟨Finset.sdiff_subset,
    fun h => (Finset.mem_sdiff.mp (h (r.sub hs))).2 hs⟩

theorem Step.advance (r : F.Step R z M) :
    Phase D η c V a U n w (H \ R) z (add R M W) := by
  have hm (s : S) : z s ∈ U s := by
    by_cases hs : s ∈ R
    · exact (r.choices _ hs).2.1 (subset_closure (r.choices _ hs).2.2.1)
    rw [r.unchanged _ hs]
    exact F.mem s
  have P : Pending D η c V (H \ R) a w z := by
    refine ⟨F.land,F.height,fun t ht => F.unsolved t (Finset.sdiff_subset ht),
      fun t ht => F.level t (Finset.sdiff_subset ht),
      fun t ht => F.stat t (Finset.sdiff_subset ht),F.event.upper.inputs hm,?_,?_,?_⟩
    · intro t ht
      obtain ⟨ht,htr⟩ := Finset.mem_sdiff.mp ht
      rw [r.unchanged t htr,F.fixed t ht]
    · intro t ht
      by_cases htr : t ∈ R
      · simp only [live,F.unsolved t (r.sub htr),↓reduceIte]
        exact (part_subset (r.choices t htr).1 (r.choices t htr).2.2.1).2
      rw [r.unchanged t htr]
      exact F.low t fun h => ht (Finset.mem_sdiff.mpr ⟨h,htr⟩)
    intro t ht i
    by_cases htr : t ∈ R
    · exact (r.choices t htr).2.2.2 i
    rw [r.unchanged t htr]
    exact F.inside t (fun h => ht (Finset.mem_sdiff.mpr ⟨h,htr⟩)) i
  refine ⟨P,F.event,fun t ht => F.pending t (Finset.sdiff_subset ht),?_,?_,?_⟩
  · intro s hs
    have hn : s ∉ R := fun hr => F.unsolved s (r.sub hr) hs
    simpa only [add,hn,↓reduceIte] using F.solved s hs
  · intro s hs ht
    by_cases hr : s ∈ R
    · obtain ⟨hp,hc,hz,_⟩ := r.choices s hr
      simp only [add,hr,↓reduceIte]
      exact ⟨hp,hz,hc⟩
    simp only [add,hr,↓reduceIte,r.unchanged s hr]
    exact F.frozen s (fun h => hs (Finset.mem_sdiff.mpr ⟨h,hr⟩)) ht
  filter_upwards [r.near,r.stable] with v hv hv' hi hz s hs ht he
  by_cases hr : s ∈ R
  · simp only [add,hr,↓reduceIte]
    exact hv' hi (fun _ h => hz _ (fun h' => (Finset.mem_sdiff.mp h').2 h)) _ hr
  simp only [add,hr,↓reduceIte] at he ⊢
  exact hv hi (fun t hn => (hz t (fun hh => hn (Finset.sdiff_subset hh))).trans
    (r.unchanged t (fun h => hn (r.sub h)))) s
      (fun h => hs (Finset.mem_sdiff.mpr ⟨h,hr⟩)) ht he

theorem transient (F : Phase D η c V a U n w H u W)
    (hs : s ∈ H) (hno : ∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays H x) :
    ∃ z M, F.Step {s} z M := by
  have val := (F.event.pos s (F.unsolved _ hs)).trans_eq (F.worth s (F.unsolved _ hs))
  obtain ⟨C,hc,hcu,hp⟩ := F.toPending.transient F.event.upper F.mem hs val hno
  have hw := (F.pending s hs).approach hc hcu
  have hcl := part_interior_approx (F.land.potential.smooth s).continuous
    (D.nondegenerate F.land.small.1.le s) hc hw
  let Z := {v | D.Inputs η v → 0 < G.allocation s v C}
  let f : (I → ℝ) → S → I → ℝ := fun y => Function.update u s y
  have hf : Continuous f := (continuous_update (A := fun _ : S => I → ℝ) s).comp
    ((continuous_const (y := u)).prodMk continuous_id)
  have he : f w = u := by rw [← F.fixed s hs]; exact Function.update_eq_self _ _
  have hn : f ⁻¹' interior (F.window ∩ Z) ∈ 𝓝 w := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [he]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (inter_mem F.stable hp))
  obtain ⟨y,hy,hyc,hyb⟩ := mem_closure_iff_nhds.mp hcl _ hn
  have nh : F.window ∩ Z ∈ 𝓝 (f y) := mem_interior_iff_mem_nhds.mp hy
  refine ⟨f y, fun _ => C, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hs,
    fun t ht => Function.update_of_ne (show t ≠ s from fun h => ht (Finset.mem_singleton.mpr h)) _ _,
    mem_of_superset nh Set.inter_subset_left,?_,?_⟩
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    simp only [f,Function.update_self]
    exact ⟨hc,hcu,hyc,fun i => (hyb i).1⟩
  filter_upwards [nh] with v hv hi _ t ht
  obtain rfl := Finset.mem_singleton.mp ht
  exact hv.2 hi

#print axioms Step.advance
#print axioms transient
end Phase
end UE.Game
