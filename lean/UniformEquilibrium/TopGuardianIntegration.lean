import UniformEquilibrium.TopGuardianSupply
import UniformEquilibrium.AllocationLift

/-! The type-two part of the global obstruction interface. These
theorems also apply to a pool shared with a second class of arrivals. -/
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

theorem Arrival.lifted (P : Arrival D η Y α K J)
    (F : Phase D η c V a U n w H u W) (h : Completion D η V a U H W Y)
    (sub : K ⊆ H) : Lifted D η α K J u := by
  intro s hs M hM x hx
  obtain ⟨adm,weak,strict⟩ := P.lift_inputs F h hs hM hx (h.pending_closure F (sub hs))
  exact F.lift h sub (P.region F.land) P.minima hs adm weak strict

theorem lift (E : Event D η c V a U n) (F : Phase D η c V a U n w H u W)
    (_ : E.Protected (Bad D η V a) H W) (Y : S → Set (I → ℝ))
    (h : Completion D η V a U H W Y) (_ : ∀ s, ¬ G.Statewise s → 0 < h.tuple.N s)
    (K : Finset S) (sub : K ⊆ H) (ob : Bad D η V a Y K) :
    (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3*η) K := by
  obtain ⟨_,_,_,P,_⟩ := ob
  exact P.top_products F h sub (P.lifted F h sub)

theorem supplies (L : F.Switch R) : L.Supplies L.pool (Bad D η V a) :=
  supplies_of_lifted L (fun _ h _ sub _ _ P => P.lifted F h sub)

theorem arrivals (E : Event D η c V a U n) (avoid : ¬ Persists D η V a U n) :
    E.Arrivals (Bad D η V a) where
  start := fun F one => start E avoid F one
  nonempty := fun h => h.nonempty
  common := fun h => h.common
  lift := fun F => lift E F
  rows := by
    intro w H u W R F _ L
    have cert : L.pool.Certified := fun _ _ _ _ hM => L.pool_mem hM
    exact ⟨L.pool,supplies L,cert.pairing avoid⟩

#print axioms arrivals
end UE.Game.Guardian
