import UniformEquilibrium.TopBottom
import UniformEquilibrium.Isolation
import UniformEquilibrium.IndexProjection

/-! The fixed-cutoff weighted loss follows from testing the minimal
exiting sets of action changes at zero-hazard score equilibria. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open UE.RareGroups
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

local instance {T : Type} [Fintype T] : MetricSpace (Law T) :=
  MetricSpace.induced Law.mass mass_injective inferInstance

structure Tests (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) where
  common : ∀ s ∈ C, m s = c
  g : ∀ s, Score A s
  cg : ∀ s ∈ C, Continuous (g s)
  tilt : ∀ s, Mix A s → I → Mix A s
  continuous : ∀ s i, Continuous (fun x => tilt s x i)
  own : ∀ s ∈ C, ∀ x i, tilt s x i i = x i
  dominates : ∀ s ∈ C, ∀ x i d, (play i (tilt s x i) d).mean
    (fun z => (G.move s z).mean fun t => m t i) - c i ≤ g s x i d
  l : I → ℝ
  pos : ∀ i, 0 < l i
  K : ℝ
  nonneg : 0 ≤ K
  bound : ∀ s ∈ C, ∀ x i, TiltBound G C x (tilt s x i) K
  F : ∀ s, Mix A s → Joint A s → ℝ
  cf : ∀ s ∈ C, ∀ a, Continuous (fun x => F s x a)
  inactive : ∀ s ∈ C, ∀ x a, Esc G C s a = 0 → F s x a = 0
  identity : ∀ s ∈ C, ∀ x,
    (joint x).mean (F s x) = ∑ i, l i * (x i).mean (g s x i)

namespace Tests
variable (T : Tests G m c C)

def Z (s : S) : Set (Mix A s) :=
  eqSet (T.g s) ∩ {x | hazard G C x = 0}

def Negative : Prop :=
  ∀ s ∈ C, ∀ x ∈ T.Z s, ∀ J ∈ groups (raw x) (Esc G C s),
    Minimal (groups (raw x) (Esc G C s)) J →
    (∀ v ∈ J, ∀ d, T.g s x v.1 d ≤ T.g s x v.1 v.2) →
    coeff (raw x) (Esc G C s) (raw x) (T.F s x) J < 0

theorem zero_weighted (s : S) (hs : s ∈ C) (x : Mix A s) (hx : x ∈ T.Z s) :
    ∑ i, T.l i * (x i).mean (T.g s x i) = 0 := by
  rw [← T.identity s hs x]
  have h : (joint x).mean (Esc G C s) = 0 :=
    (transition_mean (G := G) x (outside C)).symm.trans hx.2
  have zero (z : Joint A s) (hz : 0 < (joint x).mass z) : T.F s x z = 0 := by
    refine T.inactive s hs x z (le_antisymm ?_ (esc_nonneg _ _))
    apply nonpos_of_mul_nonpos_right _ hz
    exact (single_le_sum (f := fun a => (joint x).mass a * Esc G C s a)
      (fun a _ => mul_nonneg ((joint x).pos _) (esc_nonneg _ _)) (mem_univ z)).trans_eq h
  exact ((joint x).congr_support zero).trans ((joint x).const 0)

theorem untilted (s : S) (hs : s ∈ C) (x : Mix A s) (hx : x ∈ T.Z s) (i : I) :
    T.tilt s x i = x := by
  funext j
  apply mass_injective
  funext a
  let f (z : A s j) : ℝ := if z = a then 1 else 0
  have hb (z : Joint A s) : |f (z j)| ≤ 1 := by unfold f; split <;> norm_num
  have h := T.bound s hs x i _ 1 zero_le_one hb
  rw [hx.2,mul_zero,abs_nonpos_iff,sub_eq_zero,marginal _ j f,marginal _ j f] at h
  simpa [f,Law.mean] using h

variable [∀ s i, Nonempty (A s i)]

theorem positive (hm : Converges G m) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ eqSet (T.g s)) (i : I) :
    0 ≤ T.l i * (x i).mean (T.g s x i) := by
  obtain ⟨d,hd⟩ := (row_of_tendsto G i (hm i) s).2 (T.tilt s x i)
  rw [T.common _ hs] at hd
  exact mul_nonneg (T.pos i).le
    ((sub_nonneg.mpr hd).trans ((T.dominates s hs x i d).trans ((eqSet_iff _ _).mp hx i d)))

theorem safe (hm : Converges G m) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ T.Z s) : Good G m C 0 s x := by
  refine ⟨?_,hazard_closed (le_of_eq hx.2)⟩
  intro i d
  have upper : T.l i * (x i).mean (T.g s x i) ≤ 0 :=
    (single_le_sum (f := fun j => T.l j * (x j).mean (T.g s x j))
      (fun j _ => T.positive hm _ hs x hx.1 j) (mem_univ i)).trans_eq (T.zero_weighted _ hs x hx)
  have hi := nonpos_of_mul_nonpos_right upper (T.pos i)
  have h := (T.dominates s hs x i d).trans (((eqSet_iff _ _).mp hx.1 i d).trans hi)
  rw [T.untilted _ hs x hx i] at h
  rw [T.common _ hs,add_zero]
  exact sub_nonpos.mp h

def model (s : S) (hs : s ∈ C) : Isolation.Model (A s) (Mix A s) where
  x := raw
  g := Esc G C s
  F := T.F s
  gap x v := univ.sup' univ_nonempty (T.g s x v.1) - T.g s x v.1 v.2
  box := raw_box
  pos := esc_nonneg _
  inactive := T.inactive _ hs
  cx i d := (continuous_mass d).comp (continuous_apply i)
  cf := T.cf _ hs
  cg v := by
    have hc := (continuous_apply v.1).comp (T.cg _ hs)
    exact (Continuous.finset_sup'_apply (f := fun d x => T.g s x v.1 d) univ_nonempty
      (fun d _ => (continuous_apply d).comp hc)).sub ((continuous_apply v.2).comp hc)

theorem tested (hn : T.Negative) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ T.Z s) : (T.model s hs).Tested x := by
  intro J hJ hmin hgap
  refine hn _ hs x hx _ hJ hmin ?_
  intro v hv d
  exact (le_sup' (T.g s x v.1) (mem_univ d)).trans (sub_nonpos.mp (hgap v hv))

theorem model_near (s : S) (hs : s ∈ C) {x : Mix A s} {a : ℝ}
    (hx : Near (T.g s) x a) : (T.model s hs).Near x a := by
  intro v hv
  have hp := lt_of_le_of_ne (x v.1 |>.pos v.2) (Ne.symm hv)
  exact sub_le_iff_le_add'.mpr (sup'_le _ _ (fun d _ => hx v.1 v.2 hp d))


theorem zclosed (s : S) (hs : s ∈ C) : IsClosed (T.Z s) := by
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  exact (isClosed_eqSet (T.cg s hs)).inter (isClosed_eq hc continuous_const)

theorem identity' (s : S) (hs : s ∈ C) (x : Mix A s) :
    (T.model s hs).excess x = ∑ i, T.l i * (x i).mean (T.g s x i) :=
  T.identity s hs x

theorem isolated (hm : Converges G m) (hn : T.Negative) (s : S) (hs : s ∈ C) :
    Isolated (T.g s) (T.Z s) := by
  refine ⟨Set.inter_subset_left,T.zclosed s hs,?_⟩
  have near := (T.model s hs).isolation (T.zclosed s hs).isCompact (T.tested hn s hs)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases he : x ∈ eqSet (T.g s)
  · have hz : x ∈ T.Z s := by_contra fun h => hx ⟨he,h⟩
    refine mem_of_superset (near x hz) ?_
    intro y hy hb
    have br : Near (T.g s) y 0 := by
      intro i d hd u
      rw [add_zero]
      exact hb.1 i d hd u
    have pos : 0 ≤ (T.model s hs).excess y := by
      rw [T.identity']
      exact sum_nonneg fun i _ => T.positive hm s hs y hb.1 i
    exact hb.2 ⟨hb.1,(hazard_prob s y).trans (hy (T.model_near s hs br) pos)⟩
  exact mem_of_superset ((isClosed_eqSet (T.cg s hs)).isOpen_compl.mem_nhds he)
    (fun _ hy h => hy h.1)

theorem uniform_test (hn : T.Negative) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ∈ C, ∀ x ∈ T.Z s,
      ∀ᶠ y in 𝓝 x, Near (T.g s) y a →
        ∑ i, T.l i * (y i).mean (T.g s y i) ≤ -a * hazard G C y := by
  have chooseA (s : S) : ∃ a : ℝ, 0 < a ∧
      ∀ hs : s ∈ C, ∀ x ∈ T.Z s, (T.model s hs).Local x a := by
    by_cases hs : s ∈ C
    · obtain ⟨a,ha,ok⟩ := (T.model s hs).neighborhood (T.zclosed s hs).isCompact
        (T.tested hn s hs)
      exact ⟨a,ha,fun _ => ok⟩
    exact ⟨1,one_pos,fun h => (hs h).elim⟩
  choose a ha ok using chooseA
  have ev : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ s, b ≤ a s :=
    eventually_all.mpr fun s => nhdsWithin_le_nhds (ge_mem_nhds (ha s))
  obtain ⟨b,hb,hb'⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨b,hb',?_⟩
  intro s hs x hx
  have small := (T.model s hs).shrink (hb s) (ok s hs x hx)
  filter_upwards [small] with y hy
  intro n
  rw [← T.identity' s hs,hazard_prob]
  exact hy (T.model_near s hs n)

theorem family (hm : Converges G m) (hn : T.Negative) (hb : ∀ i, |c i| ≤ G.B) :
    ∃ F : Family G m c C, F.g = T.g ∧ F.Z = T.Z := by
  obtain ⟨a,ha,ok⟩ := T.uniform_test hn
  refine ⟨{
    common := T.common
    bounded := hb
    g := T.g
    Z := T.Z
    safe := T.safe hm
    tilt := T.tilt
    continuous := T.continuous
    own := T.own
    dominates := T.dominates
    l := T.l
    pos := T.pos
    d := a
    dpos := ha
    a := a
    apos := ha
    K := T.K
    nonneg := T.nonneg
    localTest := fun s hs x hx =>
      (ok s hs x hx).mono fun y hy => ⟨T.bound s hs y,hy⟩
  },rfl,rfl⟩

#print axioms safe
#print axioms isolated
#print axioms family
end Tests
end UE.Game.Top
