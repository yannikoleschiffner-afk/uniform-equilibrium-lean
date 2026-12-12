import UniformEquilibrium.TopGuardianMotion
import UniformEquilibrium.TopGuardianUniform

/-! At the terminal strict level a new floor can be touched in the
closure of some member components. The witness tests hold there before
any pruning, even when those new floors are not yet shared. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b r : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ} {F : Choice A}

structure Arrival (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) : Prop extends Network G C J where
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  inside : ∀ s ∈ C, U s ⊆ D.box η s
  minima : ∀ s ∈ C, Minima (U s) α
  prepared : ∀ s ∈ C, ∀ M ∈ J s, ∃ x, Allowed G D.m (ceiling α η) s M x
  tests : ∀ s ∈ C, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    Strict D η U α C s M x

theorem Certificate.arrival (P : Certificate D η U α C J) :
    Arrival D η U α C J :=
  ⟨P.toNetwork,P.common,P.inside,P.minima,P.prepared,P.tests⟩

theorem Arrival.certificate (P : Arrival D η U α C J)
    (h : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i) :
    Certificate D η U α C J :=
  ⟨P.toNetwork,P.common,P.inside,P.minima,h,P.prepared,P.tests⟩

theorem Arrival.layer (P : Arrival D η U α C J) (he : 0 < η) :
    Layer G D.m (ceiling α η) C J := by
  have box (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling α η i := by
    have h := P.inside s hs
    rw [Data.box_eq] at h
    exact sub_le_iff_le_add.mp (((P.minima s hs).bounds h).1 i)
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  exact ⟨box,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,(P.tests s hs M hM x hx).outside he box⟩

theorem Allowed.move {γ : I → ℝ} (h : Allowed G m c s M x)
    (hf : ∀ k, m s k = γ k → m s k = c k) : Allowed G m γ s M x := by
  refine ⟨h.1,?_⟩
  intro k hv hk i hi d
  have eq := hk.symm.trans (hf k hk)
  unfold reference
  rw [eq]
  exact h.2 k hv (hf k hk) i hi d

theorem Contact.has_allowed [∀ s i, Nonempty (A s i)] (hm : Converges G m)
    (R : Contact G m c C s M) :
    ∃ x, Allowed G m c s M x := by
  by_cases h : ∃ k, 1 < (M k).card ∧ m s k = c k
  · obtain ⟨k,hk,hc⟩ := h
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
    have ctrl : Controls M k := fun j hj hv => hj (R.unique _ _ hv hk)
    obtain ⟨x,hx,hp⟩ := R.protect hm ctrl ha hc
    have hx' := cut_sub hx
    refine ⟨x,hx',?_⟩
    intro l hl _ i hi d
    have eq := R.unique l k hl hk
    subst l
    simpa only [neg_zero,ctrl.baseline_eq ha hx'] using hp i hi d
  obtain ⟨x,hx,_⟩ := R.tested
  exact ⟨x,hx,fun k hv ht => (h ⟨k,hv,ht⟩).elim⟩

theorem Exterior.grow (hu : Exterior D η U C u) (sub : U ≤ W) : Exterior D η W C u := by
  intro t ht
  exact ⟨(hu _ ht).1,fun hs => ⟨sub _ ((hu _ ht).2 hs).1,((hu _ ht).2 hs).2⟩⟩

def ClosedTests (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) (F : Choice A) (β : I → ℝ) :=
  ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i → Exterior D η U C (F s M i d) ∧
    ∀ x, Allowed G D.m (ceiling α η) s M x → excess G C β (F s M i d) x i d ≤ 0

theorem Fixed.closed (h : Fixed D η U α C J F β) : ClosedTests D η U α C J F β := by
  intro s hs M hM i d hd
  obtain ⟨hu,hh⟩ := h s hs M hM i d hd
  exact ⟨hu,fun x hx => (hh x hx).le⟩

theorem closed_limit {T : Type} {l : Filter T} [l.NeBot] {f : T → I → ℝ}
    (h : Tendsto f l (𝓝 β)) (ev : ∀ᶠ n in l, Fixed D η U α C J F (f n)) :
    ClosedTests D η U α C J F β := by
  intro s hs M hM i d hd
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨(hn _ hs _ hM i d hd).1,?_⟩
  intro x hx
  have tt := h.prodMk_nhds (tendsto_const_nhds (x := x))
  have hh := ((excess_cont G C (F s M i d) i d).tendsto (β,x)).comp tt
  exact le_of_tendsto hh (ev.mono fun _ h' => ((h' s hs M hM i d hd).2 x hx).le)

#print axioms Contact.has_allowed
#print axioms closed_limit
end UE.Game.Guardian
