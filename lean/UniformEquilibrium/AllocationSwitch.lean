import UniformEquilibrium.AllocationRows
import UniformEquilibrium.Branch

/-! The binary allocation rule, with the same offset for all colorings and
all nearby changes of the remaining inputs. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R X : Finset S} {w e z₁ z₀ : I → ℝ} {B : Block D η c V H R a w u}
variable {x : Mix A s}

def switchCount (G : Game A) (s : S) (e : I → ℝ)
    (J : Finset (∀ i, Finset (A s i))) (X : Finset S) : ℕ :=
  (J.filter fun M => (G.switchRow s e M).One X).card

namespace Block
theorem Family.binary (h : B.Family s e J)
    (p : Poles (V s) (D.lo η s) (G.high s) a w e C L) (hne : C ≠ L) :
    ∃ q : ℝ, ∀ᶠ v in 𝓝 u, D.Inputs η v → ∀ (X : Finset S) (z₁ z₀ : I → ℝ),
      z₁ ∈ C → z₀ ∈ L →
      (∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) →
      (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) →
      G.allocation s v C = q + G.switchCount s e J X ∧
      G.allocation s v L = G.allocation s u (closure C ∪ closure L) - (q + G.switchCount s e J X) := by
  obtain ⟨q,hq⟩ := h.allocated p.plus p.minus hne p.plus_closure
  refine ⟨q,?_⟩
  filter_upwards [hq] with v hv hi X z₁ z₀ hz₁ hz₀ hz hw
  let K := J.filter fun M => (G.switchRow s e M).One X
  apply hv hi K (Finset.filter_subset _ _)
  intro M hm x hx
  rw [(h.1 M hm).output hx hw hz]
  by_cases hh : (G.switchRow s e M).One X
  · simpa only [K,Finset.mem_filter,hm,hh,true_and,↓reduceIte] using hz₁
  simpa only [K,Finset.mem_filter,hm,hh,true_and,↓reduceIte] using hz₀

/-- Assign the two representatives on the block and leave all other inputs fixed. -/
def paint (R X : Finset S) (z₁ z₀ : I → ℝ) (u : S → I → ℝ) (t : S) : I → ℝ :=
  if t ∈ R then (if t ∈ X then z₁ else z₀) else u t

omit [∀ s i, Nonempty (A s i)] in
theorem paint_near (B : Block D η c V H R a w u) {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 u) :
    ∃ T ∈ 𝓝 w, ∀ z₁ ∈ T, ∀ z₀ ∈ T, ∀ X, Q ∈ 𝓝 (paint R X z₁ z₀ u) := by
  have he : ∀ᶠ p : (I → ℝ) × (I → ℝ) in 𝓝 (w,w), ∀ X, paint R X p.1 p.2 u ∈ interior Q := by
    refine eventually_all.mpr fun X => ?_
    have hc : Continuous (fun p : (I → ℝ) × (I → ℝ) => paint R X p.1 p.2 u) := by
      refine continuous_pi fun t => ?_
      unfold paint
      split
      · split
        · exact continuous_fst
        · exact continuous_snd
      exact continuous_const
    have eq : paint R X w w u = u := by
      funext t
      by_cases ht : t ∈ R
      · simp [paint,ht,B.fixed _ (B.sub ht)]
      simp [paint,ht]
    exact hc.continuousAt.eventually (isOpen_interior.eventually_mem
      (show paint R X w w u ∈ interior Q by rw [eq]; exact mem_interior_iff_mem_nhds.mpr hq))
  rw [nhds_prod_eq] at he
  obtain ⟨T,ht,W,hw,hh⟩ := Filter.mem_prod_iff.mp he
  exact ⟨T ∩ W,inter_mem ht hw,fun _ hz₁ _ hz₀ X =>
    mem_interior_iff_mem_nhds.mp (hh (show (_,_) ∈ T ×ˢ W from ⟨hz₁.1,hz₀.2⟩) X)⟩


variable {P N : S → Set (I → ℝ)}
variable {J₀ : ∀ t, Finset (∀ i, Finset (A t i))}

/-- Common choices for the entire block. The input after freezing belongs to
any prescribed neighborhood of the reference input. The allocation remains
valid for subsequent perturbations that preserve the frozen labels. -/
theorem binary (B : Block D η c V H R a w u)
    (h : ∀ s ∈ R, B.Family s e (J₀ s))
    (p : ∀ s ∈ R, Poles (V s) (D.lo η s) (G.high s) a w e (P s) (N s))
    (hne : ∀ s ∈ R, P s ≠ N s) {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 u) :
    ∃ (q : S → ℝ) (z₁ z₀ : I → ℝ),
      (∀ s ∈ R, z₁ ∈ P s ∧ z₀ ∈ N s ∧ ∀ i,
        (D.lo η s i < z₁ i ∧ z₁ i < G.high s i) ∧ (D.lo η s i < z₀ i ∧ z₀ i < G.high s i)) ∧
      (∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) ∧
      ∀ X, Q ∈ 𝓝 (paint R X z₁ z₀ u) ∧
        ∀ᶠ v in 𝓝 (paint R X z₁ z₀ u), D.Inputs η v →
          (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) → ∀ s ∈ R,
          G.allocation s v (P s) = q s + G.switchCount s e (J₀ s) X ∧
          G.allocation s v (N s) = G.allocation s u (closure (P s) ∪ closure (N s)) -
            (q s + G.switchCount s e (J₀ s) X) := by
  choose! q hq' using fun s hs => (h s hs).binary (p s hs) (hne s hs)
  have he := (eventually_all_finset R).mpr hq'
  obtain ⟨T,ht,ht'⟩ := B.paint_near (inter_mem hq he)
  obtain ⟨z₁,hz₁,z₀,hz₀,hm,hz⟩ := B.representatives p ht
  refine ⟨q,z₁,z₀,hm,hz,fun X => ?_⟩
  have hh := ht' _ hz₁ _ hz₀ X
  refine ⟨mem_of_superset hh Set.inter_subset_left,?_⟩
  filter_upwards [hh] with v hv hi hw s hs
  exact hv.2 s hs hi X z₁ z₀ (hm s hs).1 (hm s hs).2.1 hz hw

#print axioms binary
#print axioms Family.binary
#print axioms paint_near
end Block
end UE.Game
