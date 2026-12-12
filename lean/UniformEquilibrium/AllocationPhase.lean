import UniformEquilibrium.AllocationFork

/-! A partially frozen tuple at one event. Later input changes preserve the
indices already made positive. Single-component states are recorded separately
because their indices can be evaluated at the completed tuple. -/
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

structure Event (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) : Prop where
  land : G.Landscape D η c V
  height : 0 < a
  upper : D.Upper η V a U
  pos : ∀ s, ¬ G.Statewise s → 0 < n s
  value : ∀ u, (∀ t, u t ∈ U t) → ∀ s, ¬ G.Statewise s → n s = G.allocation s u (U s)

/-- Previously selected non-single allocations must remain positive. -/
def StableAt (G : Game A) (D : G.Data) (η : ℝ) (U W : S → Set (I → ℝ))
    (H : Finset S) (u v : S → I → ℝ) : Prop :=
  D.Inputs η v → (∀ t ∉ H, v t = u t) → ∀ s ∉ H, ¬ G.Statewise s →
    U s ≠ closure (W s) → 0 < G.allocation s v (W s)

structure Phase (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) (w : I → ℝ) (H : Finset S)
    (u : S → I → ℝ) (W : S → Set (I → ℝ)) : Prop extends Pending D η c V H a w u where
  event : Event D η c V a U n
  pending : ∀ s ∈ H, D.Fork η V a s w (U s)
  solved : ∀ s, G.Statewise s → W s = {D.v s}
  frozen : ∀ s ∉ H, ¬ G.Statewise s →
    W s ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧ u s ∈ W s ∧ closure (W s) ⊆ U s
  stable : ∀ᶠ v in 𝓝 u, G.StableAt D η U W H u v

namespace Event

theorem start (E : Event D η c V a U n) :
    ∃ (w : I → ℝ) (H : Finset S) (u : S → I → ℝ) (W : S → Set (I → ℝ)),
      Phase D η c V a U n w H u W ∧ ∀ s ∉ H, U s = closure (W s) := by
  obtain ⟨H,w,hp,hf⟩ := E.upper.pending E.land
  have ex (s) : ∃ (x : I → ℝ) (C : Set (I → ℝ)), (s ∈ H → x = w) ∧
      (G.Statewise s → x = D.v s ∧ C = {D.v s}) ∧
      (s ∉ H → ¬ G.Statewise s → C ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
        x ∈ C ∧ (∀ i, D.lo η s i < x i) ∧ U s = closure C) := by
    by_cases hs : s ∈ H
    · exact ⟨w,U s,fun _ => rfl,fun hn => ((hp _ hs).1 hn).elim,fun hn => (hn hs).elim⟩
    by_cases ht : G.Statewise s
    · exact ⟨D.v s,{D.v s},fun hn => (hs hn).elim,fun _ => ⟨rfl,rfl⟩,
        fun _ hn => (hn ht).elim⟩
    obtain ⟨C,hc,he⟩ := hf s hs ht
    obtain ⟨y,hy⟩ := part_nonempty hc
    have hc' := part_interior_approx (E.land.potential.smooth s).continuous
      (D.nondegenerate E.land.small.1.le s) hc (subset_closure hy)
    obtain ⟨x,_,hx,hi⟩ := mem_closure_iff_nhds.mp hc' _ univ_mem
    exact ⟨x,C,fun hn => (hs hn).elim,fun hn => (ht hn).elim,
      fun _ _ => ⟨hc,hx,fun i => (hi i).1,he⟩⟩
  choose u W fixed sol low using ex
  have hun (s) : u s ∈ U s := by
    by_cases hs : s ∈ H
    · rw [fixed s hs]
      exact (hp _ hs).2.mem
    by_cases ht : G.Statewise s
    · rw [(sol _ ht).1,(E.upper s).1 ht]
      exact rfl
    obtain ⟨_,hx,_,he⟩ := low _ hs ht
    rw [he]
    exact subset_closure hx
  have he (s) (hs : s ∉ H) : U s = closure (W s) := by
    by_cases ht : G.Statewise s
    · rw [(sol _ ht).2,(E.upper s).1 ht,closure_singleton]
    exact (low s hs ht).2.2.2
  have P : Pending D η c V H a w u := by
    refine ⟨E.land,E.height,fun _ hs => (hp _ hs).1,fun _ hs => (hp _ hs).2.peak.2.1,
      fun _ hs => (hp _ hs).2.peak.2.2,E.upper.inputs hun,fixed,?_,?_⟩
    · intro s hs
      unfold live
      split
      · exact E.height
      · obtain ⟨hc,hx,_⟩ := low s hs ‹_›
        exact (part_subset hc hx).2
    intro s hs i
    by_cases ht : G.Statewise s
    · rw [(sol s ht).1]
      exact (sub_lt_self _ E.land.small.1).trans_le (D.floor_le _ ht _)
    exact (low s hs ht).2.2.1 i
  exact ⟨w,H,u,W,⟨P,E,fun _ hs => (hp _ hs).2,fun _ ht => (sol _ ht).2,
    fun _ hs ht => ⟨(low _ hs ht).1,(low _ hs ht).2.1,(he _ hs).ge⟩,
    Eventually.of_forall fun _ _ _ _ hs _ hn => (hn (he _ hs)).elim⟩,he⟩

end Event

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem mem (s : S) : u s ∈ U s := by
  by_cases hs : s ∈ H
  · rw [F.fixed _ hs]; exact (F.pending _ hs).mem
  by_cases ht : G.Statewise s
  · rw [(F.inputs _).1 ht,(F.event.upper _).1 ht]; exact rfl
  exact (F.frozen _ hs ht).2.2 (subset_closure (F.frozen _ hs ht).2.1)

theorem worth (s : S) (hs : ¬ G.Statewise s) : n s = G.allocation s u (U s) :=
  F.event.value u F.mem s hs

theorem finish (h : H = ∅) :
    ∃ hw : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → 0 < hw.N s := by
  have out (s : S) : s ∉ H := by simp [h]
  have hw : D.Tuple η V a W := fun s => ⟨F.solved s,fun ht => (F.frozen s (out s) ht).1⟩
  have hwu : W ≤ U := by
    intro s
    by_cases ht : G.Statewise s
    · rw [F.solved s ht,(F.event.upper _).1 ht]
    exact subset_closure.trans (F.frozen s (out s) ht).2.2
  have hu (s) : u s ∈ W s := by
    by_cases ht : G.Statewise s
    · rw [F.solved s ht,(F.inputs _).1 ht]; exact rfl
    exact (F.frozen s (out s) ht).2.1
  refine ⟨hw,hwu,fun s hs => ?_⟩
  by_cases he : U s = closure (W s)
  · rw [hw.single F.land F.height hs hwu he (n := n s) (fun u hv => F.event.value u hv s hs)]
    exact F.event.pos s hs
  rw [hw.N_eq F.land F.height hu hs]
  exact F.stable.self_of_nhds F.inputs (fun _ _ => rfl) _ (out _) hs he

#print axioms finish
#print axioms Event.start
end Phase
end UE.Game
