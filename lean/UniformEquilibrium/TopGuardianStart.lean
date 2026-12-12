import UniformEquilibrium.TopGuardianBoundary
import UniformEquilibrium.BranchPending

/-! A type-two arrival at the initial phase must be entirely pending.
If all its members were on single branches, their row counts would
dominate the upper indices and the arrival would persist above the event. -/
noncomputable section
namespace UE.Game.Guardian
open Filter Topology Discounted Index Occupation Morse Finset
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

theorem start (E : Event D η c V a U n) (avoid : ¬ Persists D η V a U n)
    (F : Phase D η c V a U n w H u W) (one : ∀ s ∉ H, U s = closure (W s)) :
    E.Protected (Bad D η V a) H W := by
  intro Y h _ K ob
  obtain ⟨_,α,J,P,floors,count⟩ := ob
  rcases h.pending_dichotomy F one (P.region E.land) P.minima P.common floors with sub | dis
  · exact sub
  have eq (s : S) (hs : s ∈ K) : U s = closure (Y s) := by
    have hn := disjoint_left.mp dis hs
    rw [one s hn,h.fixed s hn]
  have through' (s : S) (hs : s ∈ K) :
      closure (Y s) ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
    rw [← eq _ hs]
    exact (E.upper _).2 (P.active s hs)
  have old (s : S) (hs : s ∈ K) : n s = h.tuple.N s := by
    have active := P.active s hs
    have hm := h.tuple.outputs E.land E.height h.tuple.pick_mem s
    rw [E.value _ (fun t => h.subset t (h.tuple.pick_mem t)) _ active,
      eq _ hs,Data.Tuple.N,allocation,hm.selected_closure ((h.tuple s).2 active)]
    rfl
  obtain ⟨B,M,ne,sub,num,up⟩ := P.persist E.land h.tuple through'
  exfalso
  apply avoid
  refine ⟨B,M,ne,?_,up.mono fun _ he _ ht hu => he _ ht (h.subset.trans hu)⟩
  intro t ht
  rw [num t ht,old _ (sub ht)]
  exact count t (sub ht)

#print axioms start
end UE.Game.Guardian
