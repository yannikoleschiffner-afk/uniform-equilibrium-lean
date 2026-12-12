import UniformEquilibrium.TopGuardianLifting
import UniformEquilibrium.TopGuardianStart

/-! Each row of an arriving certificate is the full restriction of
its parent rectangle to the member set. Thus distinct rows provide
distinct offers, even if they land on the same state. -/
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

def Lifted (D : G.Data) (η : ℝ) (α : I → ℝ) (K : Finset S) (J : Menu A) (u : S → I → ℝ) :=
  ∀ s ∈ K, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    x ∈ eqSet (G.ordinary s u)

theorem Arrival.top_products (P : Arrival D η Y α K J) (F : Phase D η c V a U n w H u W)
    (h : Completion D η V a U H W Y) (sub : K ⊆ H)
    (lifted : Lifted D η α K J u) :
    (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3*η) K := by
  obtain ⟨s,hs⟩ := P.ne
  have hw := h.pending_closure F (sub hs)
  have region := P.region F.land
  have hl := (P.minima s hs).lower w hw
  refine ⟨?_,(region.at_label hl (F.pending s (sub hs)).peak.1.2).comm⟩
  intro t ht
  obtain ⟨M,hM⟩ := P.rows t ht
  obtain ⟨x,hx⟩ := P.prepared t ht M hM
  have R := (P.layer F.land.small.1).contact t ht M hM
  exact ⟨x,lifted t ht M hM x hx,(R.stays hx.1).mono sub⟩

theorem Arrival.supply_at (P : Arrival D η Y α K J) (L : F.Switch R)
    (sub : K ⊆ R) (hs : s ∈ K) (lifted : Lifted D η α K J u) :
    ∃ B ⊆ L.J s, B.card = (J s).card ∧
      ∀ N ∈ B, ∃ M ∈ J s, L.Restricted s N K M := by
  have ex (M) (hM : M ∈ J s) : ∃ N ∈ L.J s, L.Restricted s N K M := by
    obtain ⟨x,hx⟩ := P.prepared s hs M hM
    exact P.restriction L sub hs hM hx (lifted _ hs _ hM x hx)
  choose! f hf hr using ex
  have eq (M) (hM : M ∈ J s) : M = L.restrict s (f M) K :=
    (hr M hM).unique ((P.layer F.land.small.1).contact s hs M hM).ne
  refine ⟨(J s).image f,image_subset_iff.mpr hf,card_image_of_injOn ?_,?_⟩
  · intro M hM N hN he
    rw [eq M hM,eq N hN,he]
  intro N hN
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact ⟨M,hM,hr _ hM⟩

theorem supplies_of_lifted (L : F.Switch R)
    (top : ∀ Y, Completion D η V a U H W Y → ∀ K ⊆ H,
      ∀ α J, Arrival D η Y α K J → Lifted D η α K J u) :
    L.Supplies L.pool (Bad D η V a) := by
  apply L.supplies
  intro X _ Y h _ K sub ob s hs
  obtain ⟨_,α,J,P,_,count⟩ := ob
  have ht := top Y (h.earlier L.block.sub) K (sub.trans L.block.sub) α J P
  obtain ⟨B,hB,num,ex⟩ := P.supply_at L sub hs ht
  refine ⟨B,hB,by rw [num]; exact count s hs,?_⟩
  intro N hN
  obtain ⟨M,hM,r⟩ := ex N hN
  exact ⟨M,α,r,fun t ht => P.common t ht s hs,P.minima s hs,
    P.prepared _ hs _ hM,P.tests _ hs _ hM⟩

#print axioms supplies_of_lifted
end UE.Game.Guardian
