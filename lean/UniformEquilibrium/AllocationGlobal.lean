import UniformEquilibrium.AllocationObstruction

/-! Finite global descent. Choose the lowest successful division point among
the finitely many critical levels and the initial regular level. An unresolved
state supplies a strictly lower positive critical point by minimizing on its
selected component. The event theorem contradicts minimality there. -/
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

abbrev Obstacle (I S : Type) := ℝ → (S → Set (I → ℝ)) → Finset S → Prop
variable {Reg Arr : Obstacle I S}

def Event.Approach (_E : Event D η c V a U n) (Reg : Obstacle I S) : Prop :=
  ∀ᶠ t in 𝓝[>] a, ∃ W, ∃ hw : D.Tuple η V t W, U ≤ W ∧
    t ∉ heights V (D.lo η) G.high ∧ (∀ s, ¬ G.Statewise s → n s = hw.N s) ∧
      ∀ K, ¬ Reg t W K

/-- At a critical upper endpoint use the obstruction arriving from below,
before any new floor contact is processed. -/
def Data.Boundary (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (Reg Arr : Obstacle I S) (b : ℝ) :=
  if b ∈ heights V (D.lo η) G.high then Arr b else Reg b

structure Descent (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (Reg Arr : Obstacle I S) :
    Prop where
  land : G.Landscape D η c V
  high : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
    (∀ s, ∀ x ∈ D.box η s, V s x < b) → ∀ hw : D.Tuple η V b W,
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K
  regular : ∀ {a b U W}, 0 < a → a < b → (∀ t ∈ Set.Ico a b, t ∉ heights V (D.lo η) G.high) →
    D.Tuple η V a U → D.Tuple η V b W → U ≤ W →
    (∀ K, ¬ D.Boundary η V Reg Arr b W K) → ∀ K, ¬ Reg a U K
  arrivals : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → E.Arrivals (Arr a)
  birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
      F.Birth R → E.Protected (Arr a) H W → False

namespace Descent
variable (d : Descent D η c V Reg Arr)

def Success (_d : Descent D η c V Reg Arr) (b : ℝ) : Prop :=
  0 < b ∧ ∃ W, ∃ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧
    ∀ K, ¬ D.Boundary η V Reg Arr b W K

theorem initial : ∃ b, d.Success b := by
  obtain ⟨r,hr⟩ := d.land.generic.finite_heights.bddAbove
  have large : ∀ᶠ b in atTop, ∀ s, ∀ x ∈ D.box η s, V s x < b := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨t,ht⟩ := ((D.box_compact η s).image (d.land.potential.smooth s).continuous).bddAbove
    exact (eventually_gt_atTop t).mono fun _ hb x hx => (ht (Set.mem_image_of_mem _ hx)).trans_lt hb
  obtain ⟨b,hb,hbr,hbox⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop r).and large)).exists
  have hn : b ∉ heights V (D.lo η) G.high := fun h => hbr.not_ge (hr h)
  obtain ⟨W,hw,hi⟩ := Data.initial d.land hbox
  refine ⟨b,hb,W,hw,fun s hs => zero_lt_one.trans_eq (hi s hs).symm,?_⟩
  rw [Data.Boundary,ite_eq_right hn]
  exact d.high hb hn hbox hw hi

theorem event (hb : d.Success b) (ha : 0 < a) (hab : a < b)
    (gap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    ∃ U n, ∃ E : Event D η c V a U n, E.Approach Reg := by
  obtain ⟨_,W,hw,hpos,hn⟩ := hb
  obtain ⟨U,hu,sub,hval⟩ := hw.upper d.land ha hab gap
  let E : Event D η c V a U hw.N := ⟨d.land,ha,hu,hpos,hval⟩
  refine ⟨U,hw.N,E,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with t h₁ h₂
  have at' : a < t := h₁
  have tb : t < b := h₂
  have ht := ha.trans at'
  have gap' : ∀ y ∈ Set.Ico t b, y ∉ heights V (D.lo η) G.high :=
    fun y hy => gap y ⟨at'.trans_le hy.1,hy.2⟩
  obtain ⟨Y,hy,hyw,ind⟩ := hw.regular d.land ht tb gap'
  refine ⟨Y,hy,?_,gap _ ⟨at',tb⟩,ind,d.regular ht tb gap' hy hw hyw hn⟩
  intro s
  by_cases hs : G.Statewise s
  · rw [(hu s).1 hs,(hy s).1 hs]
  obtain ⟨L,⟨hl,hl'⟩,_⟩ := d.land.generic.through_continuation d.land.potential.smooth
    at' (fun y hz => gap y ⟨hz.1,hz.2.trans tb⟩) ((hy s).2 hs)
  have he := d.land.generic.through_continuation d.land.potential.smooth hab gap ((hw s).2 hs)
  rw [he.unique ⟨(hu s).2 hs,sub s⟩ ⟨hl,hl'.trans (hyw s)⟩]
  exact hl'

theorem lower (hb : d.Success b) (ha : 0 < a) (hab : a < b)
    (hc : a ∈ heights V (D.lo η) G.high)
    (gap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    d.Success a := by
  obtain ⟨U,n,E,h⟩ := d.event hb ha hab gap
  rcases Event.descend_arrivals (d.arrivals E hc h) with ⟨Y,hy,_,hp,hn⟩ | ⟨w,H,u,W,R,F,hb,hg⟩
  · refine ⟨ha,Y,hy,hp,?_⟩
    rw [Data.Boundary,ite_eq_left hc]
    exact hn
  exact (d.birth E hc h F hb hg).elim

include d in
theorem solved (s : S) : G.Statewise s := by
  by_contra hs
  obtain ⟨z,hz⟩ := d.initial
  let B := d.land.generic.finite_heights.toFinset
  have hb (t) : t ∈ B ↔ t ∈ heights V (D.lo η) G.high := Set.Finite.mem_toFinset _
  let M := (insert z B).filter d.Success
  have hm : M.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hz⟩⟩
  let b := M.min' hm
  have good : d.Success b := (Finset.mem_filter.mp (M.min'_mem hm)).2
  obtain ⟨W,hw,_⟩ := good.2
  obtain ⟨x,hx,hc,_⟩ := part_minimum_height d.land.potential.smooth ((hw s).2 hs)
  let A := B.filter fun a => 0 < a ∧ a < b
  have ne : A.Nonempty := ⟨V s x,Finset.mem_filter.mpr
    ⟨(hb _).mpr hc,d.land.potential.pos s hs x,(part_subset ((hw s).2 hs) hx).2⟩⟩
  let a := A.max' ne
  obtain ⟨hac,ha,hab⟩ := Finset.mem_filter.mp (A.max'_mem ne)
  have gap (t) (ht : t ∈ Set.Ioo a b) (hc : t ∈ heights V (D.lo η) G.high) : False :=
    ht.1.not_ge (Finset.le_max' A t (Finset.mem_filter.mpr
      ⟨(hb t).mpr hc,ha.trans ht.1,ht.2⟩))
  have ok := d.lower good ha hab ((hb _).mp hac) gap
  exact hab.not_ge (Finset.min'_le M a (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hac,ok⟩))

#print axioms solved
end Descent
end UE.Game
