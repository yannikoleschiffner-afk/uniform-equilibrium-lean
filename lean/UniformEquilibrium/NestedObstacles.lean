import UniformEquilibrium.NestedNormalize
import UniformEquilibrium.NestedBirthUpper
import UniformEquilibrium.BranchPending

/-! Regular obstructions require every newly active floor to have
already been processed. At an incoming limit, a free coordinate may
attain its floor on the closure while remaining strict on the component. -/
noncomputable section
namespace UE.Game.Nested
open Filter Topology Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {η c : ℝ} {D : G.Data} {V : S → (I → ℝ) → ℝ}

def Reg (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ tu : D.Tuple η V b U, ∃ P : File I S, ∃ α g, P.Present D η V b U α C tu.N g ∧
    P.plan.Covered D.m η α C

def Arr (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ tu : D.Tuple η V b U, ∃ P : File I S, ∃ α g, P.Present D η V b U α C tu.N g ∧
    ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, ∀ z ∈ U t, α i < z i

/-- The two propagation lemmas suffice for the complete descent interface.
In the single-incoming case the limiting file is first normalized on
the closed tuple, where its newly frozen sites are available as labels. -/
theorem sources_of (land : G.Landscape D η c V)
    (asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg D η V a U K →
      ∃ B, D.Boundary η V (Reg D η V) (Arr D η V) b W B)
    (persist : ∀ {a U α C v g} {P : File I S},
      P.Present D η V a U α C v g → P.plan.Covered D.m η α C →
      P.Gaps G V a C g → G.StrongComm D.m α η C →
      (∀ t ∈ C, U t ∈ parts (through (V t) (D.lo η t) (G.high t) a)) →
      (∀ᶠ r in 𝓝[>] a, ∀ W, ∀ tu : D.Tuple η V r W, U ≤ W →
        (∀ s, ¬ G.Statewise s → v s = tu.N s) → Reg D η V r W C)) :
    Sources D η c V (Reg D η V) (Arr D η V) := by
  refine ⟨land,?_,asc,?_,?_,?_,?_,?_⟩
  · intro b W _ _ tu box num K ob
    obtain ⟨_,P,α,g,p,full⟩ := ob
    exact p.top full (fun s hs => box s (p.live s hs)) (fun s hs => num s (p.live s hs))
  · intro a U n E _ app w H u W C F birth _
    obtain ⟨r,⟨⟨Y,tu,sub,_,eq,avoid⟩,upper⟩,hr⟩ :=
      ((app.and birth.upper).and (show ∀ᶠ r in 𝓝[>] a, a < r from self_mem_nhdsWithin)).exists
    obtain ⟨α,P,g,state,cont,cov,hm,same,shared⟩ := upper Y tu sub
    have pos := E.height.trans hr
    obtain ⟨d,hd,le,gap⟩ := state.gaps tu pos
    have frame : P.Frame D η c V r Y α C n d :=
      ⟨state.relax hd le,cont,fun t ht => birth.1.unsolved t (birth.1.sub ht),hm,same,shared,gap⟩
    obtain ⟨B,_,_,Q,δ,p,hf⟩ := frame.neutral land tu pos cov
    exact avoid B ⟨tu,Q,α,δ,p.number (fun s hs => eq s (p.live s hs)),hf⟩
  · intro a U n E _ app w H u W F one Y h _ K ob
    obtain ⟨tu,P,α,g,p,strict⟩ := ob
    have floors (s : S) (hs : s ∈ K) (i : I) (hit : ∃ z ∈ Y s, z i = D.lo η s i)
        (t : S) (ht : t ∈ K) : α i = D.lo η t i := by
      by_cases hi : i ∈ P.plan.book.members
      · exact p.toState.tight i hi t ht
      obtain ⟨z,hz,he⟩ := hit
      have low := ((p.minima s hs).bounds
        ((part_subset ((tu s).2 (p.live s hs))).trans Set.inter_subset_left)).1 i
      exact ((strict i hi s hs z hz).not_ge (he.trans_le low)).elim
    rcases h.pending_dichotomy F one (p.region land tu) p.minima p.common floors with sub | dis
    · exact sub
    have eq (s : S) (hs : s ∈ K) : U s = closure (Y s) := by
      have hn := Finset.disjoint_left.mp dis hs
      rw [one s hn,h.fixed s hn]
    obtain ⟨d,frame⟩ := p.frame land tu E.height
    obtain ⟨B,sub,com,Q,δ,q,cov,gap⟩ := frame.normalize land tu E.height h.subset eq
    have numbers (s : S) (hs : s ∈ B) : tu.N s = n s :=
      tu.single land E.height (q.live s hs) h.subset (eq s (sub hs))
        (fun v hv => E.value v hv s (q.live s hs))
    have above := persist (q.number numbers) cov gap com
      (fun t ht => (E.upper t).2 (q.live t ht))
    obtain ⟨r,⟨Z,tz,su,_,hz,avoid⟩,keep⟩ := (app.and above).exists
    exact (avoid B (keep Z tz su hz)).elim
  · rintro a Y C ⟨_,_,_,_,p,_⟩
    exact p.ne
  · rintro a Y C ⟨_,_,_,_,p,_⟩
    exact p.common
  rintro a U n w H u W F Y C h _ _ ⟨tu,_,_,_,p,_⟩
  exact p.toState.hasIncoming tu (fun _ _ => rfl) p.minima p.comm

#print axioms sources_of
end UE.Game.Nested
