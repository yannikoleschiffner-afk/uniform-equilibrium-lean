import UniformEquilibrium.NestedForward
import UniformEquilibrium.NestedObstacles

/-! A fixed account and exterior witnesses pass to the upper endpoint.
At a critical endpoint only strictness on the open component survives. -/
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


include R₀ in
theorem travel_limit (ne : C.Nonempty) (live : ∀ t ∈ C, ¬ G.Statewise t)
    (hl : l ∈ Set.Ico a₁ b) (hr : r ∈ Set.Ioc l b)
    (hm : R₀.Common C r α)
    (prior : ∀ t ∈ Set.Ico l r, ∃ β, R₀.Common C t β ∧
      P.Travel D η c V t (R₀.levels t) w β C v g) :
    P.Position D η c V r (R₀.levels r) w α C v g ∧
    P.Credit D η V r (R₀.levels r) α C v ∧
    (∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, ∀ z ∈ R₀.levels r t, α i < z i) ∧
    (r ∉ heights V (D.lo η) G.high → P.plan.Covered D.m η α C) := by
  obtain ⟨s₀,hs₀⟩ := ne
  obtain ⟨β,hm₀,h₀⟩ := prior l ⟨le_rfl,hr.1⟩
  have seg := R₀.segment hl.1 hr.2 hr.1
  have start := hl.1.trans_lt hr.1
  have ev : ∀ᶠ t in 𝓝[<] r, D.Tuple η V t (R₀.levels t) ∧
      P.Travel D η c V t (R₀.levels t) w (R₀.coord s₀ t) C v g := by
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    have low := hl.1.trans ht.1.le
    obtain ⟨γ,hγ,trav⟩ := prior t ⟨ht.1.le,ht.2⟩
    rw [R₀.coord_eq (live s₀ hs₀) low (hγ s₀ hs₀).1]
    exact ⟨R₀.tuple low,trav⟩
  have comm := weakComm_limit (R₀.tendsto_minima_left (live s₀ hs₀) start (hm s₀ hs₀).1)
    (ev.mono fun _ h => h.2.comm)
  have region := comm.region R₀.land live (fun t ht => by
    rw [Data.box_eq]
    exact (hm t ht).1.bounds ((part_subset ((seg.upper t).2 (live t ht))).trans
      Set.inter_subset_left))
  have pos : P.Position D η c V r (R₀.levels r) w α C v g := by
    refine ⟨h₀.toState.upper seg.sub,((hm s₀ hs₀).1.le (hm₀ s₀ hs₀).1 (seg.sub s₀)).trans h₀.le,
      region,comm,fun t ht => (hm t ht).1,fun t ht => (hm t ht).2,?_⟩
    exact fun i hi t ht => (h₀.gaps i hi t ht).trans (sub_le_sub hr.1.le le_rfl)
  have near := pos.matching (fun t ht => R₀.approach_left (live t ht) start)
    (r := id) (β' := R₀.coord s₀) (X := R₀.levels)
    (tendsto_id.mono_right nhdsWithin_le_nhds) (ev.mono fun _ h => h.1)
    (ev.mono fun _ h => h.2.toPosition) (ev.mono fun _ h => h.2.full)
  obtain ⟨t,iff,_,p⟩ := (near.and_eventually ev).exists
  have strict (i : I) (hi : i ∉ P.plan.book.members) (s : S) (hs : s ∈ C) :
      D.lo η s i < β i := by
    unfold Data.lo
    linarith only [h₀.full i hi s hs]
  refine ⟨pos,iff.mp p.credit,fun i hi s hs =>
    seg.strict_top (live s hs) (hm₀ s hs).1 (hm s hs).1 (strict i hi s hs),?_⟩
  intro hn i hi s hs
  have gap (t) (ht : t ∈ Set.Icc l r) : t ∉ heights V (D.lo η) G.high := by
    rcases ht.2.eq_or_lt with he | ht'
    · exact he.symm ▸ hn
    exact seg.gap t ⟨ht.1,ht'⟩
  have hf := R₀.land.generic.minima_floor_iff R₀.land.potential.smooth
    hr.1 gap ((seg.lower s).2 (live s hs)) ((seg.upper s).2 (live s hs))
      (seg.sub s) (hm₀ s hs).1 (hm s hs).1 i
  have hn' : α i ≠ D.lo η s i := fun e => (strict i hi s hs).ne' (hf.mpr e)
  have lt : D.lo η s i < α i := lt_of_le_of_ne (region.box s hs i).1 hn'.symm
  unfold Data.lo at lt
  linarith only [lt]

#print axioms travel_limit
end File
end UE.Game.Nested
