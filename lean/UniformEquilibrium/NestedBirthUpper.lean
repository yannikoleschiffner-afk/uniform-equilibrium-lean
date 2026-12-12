import UniformEquilibrium.NestedBirthUpperIndex
import UniformEquilibrium.BranchUpper

/-! Every upper tuple has interior exterior witnesses close to the
reference input. The closures over the birth class all tend to the
singleton. This controls every choice of minimizing contacts. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w α : I → ℝ} {u v E : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {y : I → I → ℝ}

variable [∀ s i, Nonempty (A s i)]
variable {U W Y : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem close_exterior (F : Phase D η c V b U n w H u W)
    (tu : D.Tuple η V r Y) (sub : U ≤ Y) (C : Finset S)
    {R : Set (S → I → ℝ)} (hR : R ∈ 𝓝 u) :
    ∃ v ∈ R, D.Inputs η v ∧ Guardian.Exterior D η Y C v := by
  let T (s : S) := {z | z ∈ Y s ∧ (¬ G.Statewise s → z ∈ interior (D.box η s))}
  have app : u ∈ closure (Set.univ.pi T) := by
    rw [closure_pi_set]
    intro s _
    have hu := sub s (F.mem s)
    by_cases h : G.Statewise s
    · exact subset_closure ⟨hu,fun hn => (hn h).elim⟩
    refine mem_closure_iff_nhds.mpr fun M hM => ?_
    obtain ⟨z,hz,hz',hint⟩ := F.land.interior_label ((tu s).2 h)
      (subset_closure hu) hM
    exact ⟨z,hz',hz,fun _ => hint⟩
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp app R hR
  have inside (s : S) := hv' s (Set.mem_univ _)
  have inp := tu.inputs (fun s => (inside s).1)
  exact ⟨v,hv,inp,fun s _ => ⟨(inp s).1,fun hs => ⟨(inside s).1,(inside s).2 hs⟩⟩⟩

theorem upper_geometry (h : F.Birth C) (hs₀ : s₀ ∈ C)
    {Q : Set (I → ℝ)} {T : Set (I → I → ℝ)} (hQ : Q ∈ 𝓝 w) (hT : T ∈ 𝓝 (fun _ => w)) :
    ∀ᶠ r in 𝓝[>] b, ∀ Y, D.Tuple η V r Y → U ≤ Y →
      (∀ s ∈ C, ∀ t ∈ C, Y s = Y t) ∧ (∀ s ∈ C, w ∈ Y s) ∧
      ∃ α ∈ Q, (∀ s ∈ C, Minima (Y s) α) ∧
        (∀ i, i ∉ members D η C w → ∀ s ∈ C, D.lo η s i < α i) ∧
        (∀ y : I → I → ℝ, (∀ i, y i ∈ closure (Y s₀)) → y ∈ T) ∧
        ∀ x ∈ closure (Y s₀), SharedContact D η c V C x := by
  have B := h.1
  have ns (s : S) (hs : s ∈ C) := B.unsolved s (B.sub hs)
  have top (s : S) (hs : s ∈ C) :
      ({w} : Set (I → ℝ)) ∈ parts (through (V s) (D.lo η s) (G.high s) b) := by
    rw [← h.2.1 s hs]
    exact (F.event.upper s).2 (ns s hs)
  have minw : Minima ({w} : Set (I → ℝ)) w := by
    refine ⟨fun z hz => ?_,fun _ => ⟨w,subset_closure rfl,rfl⟩⟩
    rw [closure_singleton,Set.mem_singleton_iff] at hz
    exact hz.ge
  have same := B.region.upper_common top minw (fun _ hs => B.shared_floor hs)
  have mins := B.land.upper_near (top s₀ hs₀) minw hQ
  have floors : ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ({w} ∩ X : Set (I → ℝ)).Nonempty → ∀ β, Minima X β →
        ∀ i, β i = D.lo η s i ↔ w i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      B.land.upper_floors (top s hs) minw
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hT
  let O := {x | ∀ s ∈ C, ∀ t ∈ C, V t x = V s x}
  have hw : O ∈ 𝓝 w := by
    change ∀ᶠ x in 𝓝 w, ∀ s ∈ C, ∀ t ∈ C, V t x = V s x
    exact eventually_all.mpr fun _ => eventually_all.mpr fun hs =>
      eventually_all.mpr fun _ => eventually_all.mpr fun ht => B.agree ht hs
  have clos := upper_part_subset (B.land.potential.smooth s₀).continuous (top s₀ hs₀)
    (B.land.generic.finite_through B.land.potential.smooth s₀ b)
    (Metric.isOpen_ball.inter (isOpen_interior (s := O)))
    (Set.singleton_subset_iff.mpr ⟨Metric.mem_ball_self hd,mem_interior_iff_mem_nhds.mpr hw⟩)
  filter_upwards [same,mins,floors,mem_nhdsWithin_of_mem_nhds clos] with r hsame hm hf hc
  intro Y tu sub
  have strict (s : S) (hs : s ∈ C) := (tu s).2 (ns s hs)
  have mem (s : S) (hs : s ∈ C) : w ∈ Y s :=
    sub s (by rw [h.2.1 s hs]; exact rfl)
  have hit (s : S) (hs : s ∈ C) : ({w} ∩ Y s : Set (I → ℝ)).Nonempty :=
    ⟨w,rfl,mem s hs⟩
  have eq (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) : Y s = Y t :=
    hsame s hs t ht _ (strict s hs) _ (strict t ht) (hit s hs) (hit t ht)
  obtain ⟨α,hα⟩ := part_minima (strict s₀ hs₀)
  have hall (s : S) (hs : s ∈ C) : Minima (Y s) α := by rwa [eq s hs s₀ hs₀]
  have near := hc _ (strict s₀ hs₀) (hit s₀ hs₀)
  refine ⟨eq,mem,α,hm _ (strict s₀ hs₀) (hit s₀ hs₀) α hα,hall,?_,?_,?_⟩
  · intro i hi s hs
    have low := ((hall s hs).bounds ((part_subset (strict s hs)).trans Set.inter_subset_left)).1 i
    exact lt_of_le_of_ne low (fun he => hi ((mem_iff B hs i).mpr
      ((hf s hs _ (strict s hs) (hit s hs) α (hall s hs) i).mp he.symm)))
  · intro y hy
    refine hd' ?_
    rw [Metric.mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff hd).mpr fun i => by
      simpa only [Metric.mem_ball,dist_eq_norm,Pi.sub_apply] using (near (hy i)).1
  intro x hx
  refine ⟨B.land,ns,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact closure_minimal ((part_subset (strict s hs)).trans Set.inter_subset_left)
      isClosed_Icc (by rwa [eq s hs s₀ hs₀])
  intro s hs t ht
  exact (show ∀ᶠ z in 𝓝 x, z ∈ O from mem_interior_iff_mem_nhds.mp (near hx).2).mono
    fun _ hz => hz s hs t ht

#print axioms upper_geometry
end UE.Game.Nested.Birth

namespace UE.Game.Phase.Birth
open Filter Topology Nested Nested.Birth SharedContact Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

/-- The initial file in every sufficiently close upper tuple. The
class may still need a neutral contraction at the lower threshold. -/
theorem upper (h : F.Birth C) :
    ∀ᶠ r in 𝓝[>] b, ∀ Y, D.Tuple η V r Y → U ≤ Y →
      ∃ (α : I → ℝ) (P : File I S) (g : ℝ), P.State D η Y α C n g ∧
        P.Contacts D η V r Y C ∧ P.plan.Covered D.m η α C ∧
        (∀ s ∈ C, Minima (Y s) α) ∧ (∀ s ∈ C, ∀ t ∈ C, Y s = Y t) ∧
        (∀ k, k ∉ P.plan.book.members → SharedContact D η c V C (P.pt k)) := by
  obtain ⟨s₀,hs₀⟩ := h.1.bottom.1
  obtain ⟨E,g,Q,T,R,hQ,hT,hR,ext,near⟩ := rise_near h hs₀
  filter_upwards [upper_geometry h hs₀ hQ hT,self_mem_nhdsWithin] with r hx hr
  intro Y tu sub
  obtain ⟨same,mem,α,hα,hm,strict,small,share⟩ := hx Y tu sub
  obtain ⟨v,hv,inp,hext⟩ := close_exterior F tu sub C hR
  obtain ⟨lim,gap⟩ := ext v hv inp
  have B := h.1
  have lo (s : S) (hs : s ∈ C) : D.lo η s ≤ α :=
    ((hm s hs).bounds ((part_subset ((tu s).2 (B.unsolved s (B.sub hs)))).trans
      Set.inter_subset_left)).1
  have le : α ≤ w := (hm s₀ hs₀).lower _ (subset_closure (mem s₀ hs₀))
  have fixed (k : I) (hk : k ∈ members D η C w) : w k = α k :=
    le_antisymm (((mem_iff B hs₀ k).mp hk).trans_le (lo s₀ hs₀ k)) (le k)
  have ex (k : I) : ∃ z ∈ closure (Y s₀), z k = α k ∧ (k ∈ members D η C w → z = w) := by
    by_cases hk : k ∈ members D η C w
    · exact ⟨w,subset_closure (mem s₀ hs₀),fixed k hk,fun _ => rfl⟩
    obtain ⟨z,hz,hkz⟩ := (hm s₀ hs₀).attain k
    exact ⟨z,hz,hkz,fun h => (hk h).elim⟩
  choose y hy own fr using ex
  have point (k : I) (s : S) (hs : s ∈ C) : y k ∈ closure (Y s) := by
    rw [same s hs s₀ hs₀]
    exact hy k
  have facts (k : I) (hk : k ∉ members D η C w) (s : S) (hs : s ∈ C) :
      Facing (V s) (D.lo η s) (G.high s) k (y k) ∧ V s (y k) = r := by
    have hc := (tu s).2 (B.unsolved s (B.sub hs))
    have sm := B.land.potential.smooth s
    have low (z : I → ℝ) (hz : z ∈ Y s) : y k k < z k :=
      (own k).trans_lt ((hm s hs).strict sm.continuous hc (strict k hk s hs) z hz)
    exact ⟨facing sm hc (point k s hs) low,contact_height sm.continuous hc (point k s hs) low⟩
  have move : Moving D η c V b C w E g α y v :=
    ⟨inp,lim,gap,le,lo,strict,fr,fun k => (hm s₀ hs₀).lower _ (hy k),own,
      fun k _ => share _ (hy k),fun k hk s hs => (facts k hk s hs).1,
      fun k hk s hs => le_of_lt (lt_of_lt_of_eq hr (facts k hk s hs).2.symm)⟩
  obtain ⟨ok,carry⟩ := near α hα y (small y hy) v hv move
  let P : File I S := ⟨rise D η C w E (V s₀) (α,y,v),fun _ => C,fun _ => v,y⟩
  have st : P.State D η Y α C n g := by
    refine ⟨B.bottom.1,Finset.Subset.refl _,ok,carry,fun _ => Finset.Subset.refl _,
      fun _ s hs => B.unsolved s (B.sub hs),fun _ => inp,fun _ => hext,
      fun _ _ => rfl,?_,own,move.above,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
    · intro i hi t ht
      change y i ∈ Y t
      rw [fr i hi]
      exact mem _ ht
    · intro i hi
      exact ite_eq_left (show i ∈ members D η C w from hi)
    intro i hi
    exact ite_eq_right (show i ∉ members D η C w from hi)
  have contacts : P.Contacts D η V r Y C :=
    ⟨fun k _ => point k,move.face,fun k hk s hs => (facts k hk s hs).2,
      fun _ hk _ hs => move.free_row hk hs₀ hs⟩
  refine ⟨α,P,g,st,contacts,?_,hm,same,move.share⟩
  intro k hk s hs
  have hlt := strict k hk s hs
  unfold Data.lo at hlt
  linarith only [hlt]

#print axioms upper
end UE.Game.Phase.Birth
