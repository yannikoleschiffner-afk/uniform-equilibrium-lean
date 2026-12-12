import UniformEquilibrium.AllocationPlan

/-! Any completion can be evaluated arbitrarily close to the frozen inputs.
The branch formula thus computes its actual lower indices, even if some
other states have yet to make their choices. -/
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

variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {Y M : S → Set (I → ℝ)} {z : S → I → ℝ}

structure Completion (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (a : ℝ) (U : S → Set (I → ℝ)) (H : Finset S)
    (W Y : S → Set (I → ℝ)) : Prop where
  tuple : D.Tuple η V a Y
  subset : Y ≤ U
  fixed : ∀ s ∉ H, Y s = W s

namespace Completion

omit [∀ s i, Nonempty (A s i)] in
theorem earlier (h : Completion D η V a U (H \ R) (Phase.add R M W) Y) (hs : R ⊆ H) :
    Completion D η V a U H W Y := by
  refine ⟨h.tuple,h.subset,fun s hn => ?_⟩
  rw [h.fixed s (fun h => hn (Finset.sdiff_subset h))]
  simp only [Phase.add,show s ∉ R from fun h => hn (hs h),↓reduceIte]

omit [∀ s i, Nonempty (A s i)] in
theorem chose (h : Completion D η V a U (H \ R) (Phase.add R M W) Y) (hs : s ∈ R) :
    Y s = M s := by
  rw [h.fixed s (fun h => (Finset.mem_sdiff.mp h).2 hs)]
  simp only [Phase.add,hs,↓reduceIte]

theorem near (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W)
    (hz : ∀ t ∈ H, z t = w ∨ z t ∈ Y t) (hf : ∀ t ∉ H, z t = u t)
    {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 z) :
    ∃ v ∈ Q, (∀ t, z t ∈ Y t → v t = z t) ∧ ∀ t, v t ∈ Y t := by
  let L (s : S) : Set (I → ℝ) := if z s ∈ Y s then {z s} else Y s
  have hc : z ∈ closure (Set.univ.pi L) := by
    rw [closure_pi_set]
    intro t _
    change z t ∈ closure (L t)
    unfold L
    split
    · exact subset_closure rfl
    next hn =>
      by_cases ht : t ∈ H
      · rw [(hz _ ht).resolve_right hn]
        have hu := F.unsolved t ht
        exact (F.pending t ht).approach ((h.tuple t).2 hu)
          (closure_minimal (h.subset t) (part_closed ((F.event.upper t).2 hu)
            (through_closed (F.land.potential.smooth t).continuous _ _ _)))
      exfalso
      apply hn
      rw [hf _ ht,h.fixed _ ht]
      by_cases hu : G.Statewise t
      · rw [F.solved t hu,(F.inputs _).1 hu]; exact rfl
      exact (F.frozen _ ht hu).2.1
  obtain ⟨v,hv,hm⟩ := mem_closure_iff_nhds.mp hc _ hq
  refine ⟨v,hv,fun t ht => ?_,fun t => ?_⟩
  · simpa only [L,ht,↓reduceIte,Set.mem_singleton_iff] using hm t (Set.mem_univ _)
  have he := hm t (Set.mem_univ _)
  by_cases ht : z t ∈ Y t
  · simp only [L,ht,↓reduceIte,Set.mem_singleton_iff] at he
    exact he.symm ▸ ht
  simpa only [L,ht,↓reduceIte] using he

theorem frozen_mem (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W) {t : S} (ht : t ∉ H) : u t ∈ Y t := by
  rw [h.fixed t ht]
  by_cases hu : G.Statewise t
  · rw [F.solved t hu,(F.inputs _).1 hu]; exact rfl
  exact (F.frozen t ht hu).2.1

theorem positive (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W) (hs : s ∉ H) (hu : ¬ G.Statewise s) :
    0 < h.tuple.N s := by
  by_cases he : U s = closure (W s)
  · rw [← h.fixed _ hs] at he
    rw [h.tuple.single F.land F.height hu h.subset he (n := n s)
      (fun v hv => F.event.value v hv s hu)]
    exact F.event.pos s hu
  obtain ⟨v,hv,hw,hy⟩ := h.near F (z := u) (fun t ht => Or.inl (F.fixed t ht))
    (fun _ _ => rfl) (Q := F.window) F.stable
  rw [h.tuple.N_eq F.land F.height hy hu,h.fixed _ hs]
  exact hv (h.tuple.inputs hy) (fun t ht => hw t (h.frozen_mem F ht)) s hs hu he

theorem index (L : F.Switch R)
    (h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y)
    (hs : s ∈ R) : h.tuple.N s = L.value s X := by
  have hz (t) (ht : t ∈ R) : L.labels X t ∈ Y t := by
    rw [h.chose ht]
    by_cases hx : t ∈ X <;> simp only [Phase.Switch.labels,Block.paint,Phase.Switch.side,
      ht,hx,↓reduceIte]
    · exact (L.inside t ht).1
    exact (L.inside t ht).2.1
  have hh (t) (ht : t ∈ H) : L.labels X t = w ∨ L.labels X t ∈ Y t := by
    by_cases hr : t ∈ R
    · exact Or.inr (hz t hr)
    exact Or.inl (by simp [Phase.Switch.labels,Block.paint,hr,F.fixed t ht])
  have hf (t) (ht : t ∉ H) : L.labels X t = u t := by
    simp [Phase.Switch.labels,Block.paint,show t ∉ R from fun hr => ht (L.block.sub hr)]
  have he := (L.rule X).2
  obtain ⟨v,hv,hw,hy⟩ := (h.earlier L.block.sub).near F hh hf (Q := {v |
    D.Inputs η v → (∀ t ∈ R, v t = if t ∈ X then L.z₁ else L.z₀) → ∀ t ∈ R,
      G.allocation t v (L.pos t) = L.q t + G.switchCount t L.e (L.J t) X ∧
      G.allocation t v (L.neg t) = n t - (L.q t + G.switchCount t L.e (L.J t) X)}) he
  have ht := hv (h.tuple.inputs hy)
    (fun t hh => by rw [hw t (hz t hh)]; simp [Phase.Switch.labels,Block.paint,hh]) s hs
  rw [h.tuple.N_eq F.land F.height hy (F.unsolved _ (L.block.sub hs)),h.chose hs]
  by_cases hx : s ∈ X <;>
    simp only [Phase.Switch.side,Phase.Switch.value,Phase.Switch.rowValue,hx,↓reduceIte,ht]

#print axioms positive
#print axioms index
end Completion
end UE.Game
