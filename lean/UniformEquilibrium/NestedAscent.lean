import UniformEquilibrium.NestedLimit

/-! Regular ascent, with restarts only after a strict fall in the
number of states. The index allocation stays fixed on a regular interval. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}
open scoped ContDiff
namespace File
variable {a₁ r l : ℝ} (R₀ : Regular D η c V a₁ b U W)

theorem Present.travel (p : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) (hb : 0 < b)
    (hc : P.plan.Covered D.m η α C) :
    ∃ d, P.Travel D η c V b U α α C v d := by
  obtain ⟨d,hd,le,gap⟩ := p.toState.gaps tu hb
  exact ⟨d,⟨p.toState.relax hd le,le_rfl,p.region land tu,p.comm,p.minima,p.common,gap⟩,hc,p.credit⟩

abbrev Memory (I S : Type) := File I S × (I → ℝ) × ℝ

def along (m : Memory I S) (K : Finset S) (t : ℝ) (β : I → ℝ) :=
  m.1.Travel D η c V t (R₀.levels t) m.2.1 β K R₀.lower.N m.2.2

include R₀
theorem advance (ne : C.Nonempty) (hr : r ∈ Set.Ico a₁ b)
    (m : Memory I S) (h : along R₀ m C r α) :
    R₀.Progress (along R₀) m C r α := by
  change m.1.Travel D η c V r (R₀.levels r) m.2.1 α C R₀.lower.N m.2.2 at h
  by_cases strong : G.StrongComm D.m α η C
  · refine .inl ⟨h.reg,?_⟩
    have up := h.forward strong (fun s hs => R₀.closure_part hr (h.reg.unsolved s hs))
    filter_upwards [self_mem_nhdsWithin,up] with t ht hu β hm
    obtain ⟨γ,hγ⟩ := hu (R₀.levels t) (R₀.tuple (hr.1.trans (le_of_lt ht)))
      (R₀.mono hr.1 (le_of_lt ht))
    obtain ⟨s,hs⟩ := ne
    rw [(hm s hs).1.unique (hγ.minima s hs)]
    exact hγ
  obtain ⟨Q,p,hc⟩ := h.real
  have pos := R₀.pos.trans_le hr.1
  obtain ⟨d,frm⟩ := p.frame R₀.land (R₀.tuple hr.1) pos
  obtain ⟨B,hB,com,R,e,hR,cov⟩ := frm.neutral R₀.land (R₀.tuple hr.1) pos hc
  obtain ⟨f,hf⟩ := hR.travel R₀.land (R₀.tuple hr.1) pos cov
  refine .inr ⟨B,⟨hB,?_⟩,hR.ne,(R,α,f),hf⟩
  intro sub
  exact strong ((Finset.Subset.antisymm hB sub) ▸ com)

theorem endpoint (ne : C.Nonempty) (live : ∀ t ∈ C, ¬ G.Statewise t)
    (hl : l ∈ Set.Ico a₁ b) (hr : r ∈ Set.Ioc l b) (m : Memory I S)
    (hm : R₀.Common C r α)
    (prior : ∀ t ∈ Set.Ico l r, ∃ β, R₀.Common C t β ∧ along R₀ m C t β) :
    (r < b → along R₀ m C r α) ∧
    (r = b → D.Boundary η V (Reg D η V) (Arr D η V) b W C) := by
  obtain ⟨pos,cred,strict,full⟩ := travel_limit R₀ (P := m.1) (w := m.2.1) (g := m.2.2)
    (v := R₀.lower.N) ne live hl hr hm prior
  constructor
  · exact fun lt => ⟨pos,full (R₀.gap _ ⟨hl.1.trans hr.1.le,lt⟩),cred⟩
  intro he
  subst r
  obtain ⟨Q,hQ,eq⟩ := pos.realize cred
  rw [R₀.right] at hQ strict
  have p := hQ.number (n := R₀.upper.N) (fun s hs => R₀.indices (live s hs))
  by_cases ev : b ∈ heights V (D.lo η) G.high
  · rw [Data.Boundary,ite_eq_left ev]
    exact ⟨R₀.upper,Q,α,m.2.2,p,by rw [eq]; exact strict⟩
  rw [Data.Boundary,ite_eq_right ev]
  exact ⟨R₀.upper,Q,α,m.2.2,p,by unfold Scheme.Covered; rw [eq]; exact full ev⟩

theorem ascent (K : Finset S) (obs : Reg D η V a₁ U K) :
    ∃ B, D.Boundary η V (Reg D η V) (Arr D η V) b W B := by
  obtain ⟨_,P,α,g,p,full⟩ := obs
  obtain ⟨d,tr⟩ := p.travel R₀.land R₀.lower R₀.pos full
  have init : along R₀ (P,α,d) K a₁ α := by
    unfold along
    rw [R₀.left]
    exact tr
  have comm : R₀.Common K a₁ α := by
    intro s hs
    simp only [R₀.left]
    exact ⟨p.minima s hs,p.common s hs⟩
  obtain ⟨B,_,_,_,_,_,arr⟩ := R₀.ascent_with_cuts
    (T := fun _ C _ => D.Boundary η V (Reg D η V) (Arr D η V) b W C)
    p.ne p.live comm (p.toState.floors full) init
    (fun _ _ ne _ hr m _ _ _ hy => advance R₀ ne hr m hy)
    (fun _ sub ne _ hl _ hr m _ hm prior =>
      endpoint R₀ ne (fun s hs => p.live s (sub hs)) hl hr m hm prior)
  exact ⟨B,arr⟩

#print axioms ascent
end File
end UE.Game.Nested
