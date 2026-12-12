import UniformEquilibrium.Pending
import UniformEquilibrium.MorseLimits

/-!
The sign of a tangent direction labels the incident components at every
state of a common block. Component membership is local near the critical
point, even when some pairs of branches reconnect farther out.
-/
noncomputable section
namespace UE.Morse
open Filter Set Topology
open scoped ContDiff
variable {I : Type}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi w e : I → ℝ} {a : ℝ} {X Y L M : Set (I → ℝ)}

structure Poles (V : (E) → ℝ) (lo hi : E) (a : ℝ) (w e : E) (X Y : Set (E)) : Prop where
  plus : X ∈ parts (below V lo hi a)
  minus : Y ∈ parts (below V lo hi a)
  plus_closure : w ∈ closure X
  minus_closure : w ∈ closure Y
  rays : ∀ᶠ r : ℝ in 𝓝[>] 0, w + r • e ∈ X ∧ w - r • e ∈ Y
  sides : ∀ᶠ z in 𝓝 w, z ∈ below V lo hi a →
    (fderiv ℝ V z e ≤ 0 → z ∈ X) ∧ (0 ≤ fderiv ℝ V z e → z ∈ Y)
  cover : ∀ C ∈ parts (below V lo hi a), w ∈ closure C → C = X ∨ C = Y

namespace Poles
variable (p : Poles V lo hi a w e X Y)
include p

theorem flip : Poles V lo hi a w (-e) Y X := by
  refine ⟨p.minus, p.plus, p.minus_closure, p.plus_closure, ?_, ?_,
    fun C hc hcw => (p.cover C hc hcw).symm⟩
  · filter_upwards [p.rays] with t ht
    simpa [sub_eq_add_neg] using ht.symm
  filter_upwards [p.sides] with z hz h
  simpa only [map_neg,neg_nonpos,neg_nonneg] using (hz h).symm

theorem distinct (hL : L ∈ parts (below V lo hi a)) (hM : M ∈ parts (below V lo hi a))
    (hwL : w ∈ closure L) (hwM : w ∈ closure M) (hne : L ≠ M) :
    X ≠ Y := by
  rintro rfl
  exact hne ((or_self_iff.mp (p.cover L hL hwL)).trans (or_self_iff.mp (p.cover M hM hwM)).symm)

theorem signs (h : X ≠ Y) :
    ∀ᶠ z in 𝓝 w,
      (z ∈ X ↔ z ∈ below V lo hi a ∧ fderiv ℝ V z e < 0) ∧
      (z ∈ Y ↔ z ∈ below V lo hi a ∧ 0 < fderiv ℝ V z e) := by
  filter_upwards [p.sides] with z hz
  constructor
  · constructor
    · intro hx
      have hb := part_subset p.plus hx
      exact ⟨hb, lt_of_not_ge (fun h' => h (part_eq_of_meet p.plus p.minus hx ((hz hb).2 h')))⟩
    exact fun ⟨hb,h'⟩ => (hz hb).1 h'.le
  constructor
  · intro hy
    have hb := part_subset p.minus hy
    exact ⟨hb, lt_of_not_ge (fun h' => h (part_eq_of_meet p.plus p.minus ((hz hb).1 h') hy))⟩
  exact fun ⟨hb,h'⟩ => (hz hb).2 h'.le

/-- At a varying controller, one excluded coordinate slice separates
the entire two incoming components by connectedness. -/
theorem separate {k : I} (hk : 0 < e k)
    (h : ∀ z ∈ below V lo hi a, z k ≠ w k) :
    (∀ z ∈ X, w k < z k) ∧ (∀ z ∈ Y, z k < w k) := by
  obtain ⟨r,hr,hx,hy⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and p.rays).exists
  have hp := mul_pos hr hk
  constructor
  · intro z hz
    by_contra! hle
    obtain ⟨u,hu,hu'⟩ := (part_preconnected p.plus).intermediate_value hz hx
      (continuous_apply k).continuousOn (show w k ∈ Icc (z k) ((w + r • e) k) from
        ⟨hle, by simpa using hp.le⟩)
    exact h u (part_subset p.plus hu) hu'
  intro z hz
  by_contra! hle
  obtain ⟨u,hu,hu'⟩ := (part_preconnected p.minus).intermediate_value hy hz
    (continuous_apply k).continuousOn (show w k ∈ Icc ((w - r • e) k) (z k) from
      ⟨by simpa using hp.le, hle⟩)
  exact h u (part_subset p.minus hu) hu'

end Poles
end UE.Morse

namespace UE.Game.Block
open Filter Set Topology Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable (B : Block D η c V H C b w u)
include B

theorem agree (hs : s ∈ C) (ht : t ∈ C) : V s =ᶠ[𝓝 w] V t :=
  B.land.potential.common B.region.unsolved B.region.box B.land.small.1
    B.land.small.2.le B.region.comm hs ht

theorem bounds (hs : s ∈ C) : w ∈ Icc (D.lo η s) (G.high s) := by
  rw [← Data.box_eq]
  exact B.region.box s hs

theorem free_iff (hs : s ∈ C) (ht : t ∈ C) (j : I) :
    j ∈ free (D.lo η s) (G.high s) w ↔ j ∈ free (D.lo η t) (G.high t) w := by
  rw [mem_free, mem_free]
  exact ⟨fun h => ⟨lt_of_le_of_ne ((B.bounds ht).1 j) (fun he =>
    h.1.ne (B.shared_floor ht j he.symm s hs).symm),h.2⟩,
    fun h => ⟨lt_of_le_of_ne ((B.bounds hs).1 j) (fun he =>
    h.1.ne (B.shared_floor hs j he.symm t ht).symm),h.2⟩⟩

theorem down_of_down (hs : s ∈ C) (ht : t ∈ C) (h : Down D η V s w e) :
    Down D η V t w e := by
  refine ⟨B.stat t (B.sub ht),
    fun j hj => h.tangent j (fun h' => hj ((B.free_iff hs ht j).mp h')), ?_⟩
  rw [Bend, ← (B.agree hs ht).fderiv.fderiv_eq]
  exact h.negative

theorem down_of_incoming (hs : s ∈ C) {X : Set (I → ℝ)}
    (hx : X ∈ parts (below (V s) (D.lo η s) (G.high s) b)) (hw : w ∈ closure X) :
    ∃ e, Down D η V s w e := by
  have h := B.stat s (B.sub hs)
  rcases B.land.generic.birth_or_negative (B.land.potential.smooth s) (B.bounds hs) h with
    hm | ⟨e,he,hn⟩
  · obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hw _ hm
    have hb := part_subset hx hz'
    have lt : V s z < V s w := (show V s z < b from hb.2).trans_eq (B.level s (B.sub hs)).symm
    exact (lt.not_gt (hz hb.1 (fun eq => lt.ne (congrArg (V s) eq)))).elim
  exact ⟨e,h,he,hn⟩

theorem branches (hs : s ∈ C) (h : Down D η V s w e) :
    ∃ X Y : S → Set (I → ℝ), ∀ t ∈ C, Poles (V t) (D.lo η t) (G.high t) b w e (X t) (Y t) := by
  have step (t : S) (ht : t ∈ C) :
      ∃ X Y, Poles (V t) (D.lo η t) (G.high t) b w e X Y := by
    have d := B.down_of_down hs ht h
    obtain ⟨X,Y,hx,hy,hx',hy',hr,hd,hz⟩ :=
      negative_branches (B.land.potential.smooth t) (B.bounds ht)
        d.tangent.feasible d.tangent.neg.feasible d.stat d.negative
    rw [← B.level t (B.sub ht)]
    exact ⟨X,Y,hx,hy,hx',hy',hr,hd,hz⟩
  choose! X Y hp using step
  exact ⟨X,Y,hp⟩

variable {X Y : S → Set (I → ℝ)}
    (p : ∀ t ∈ C, Poles (V t) (D.lo η t) (G.high t) b w e (X t) (Y t))

theorem box_local (hs : s ∈ C) (ht : t ∈ C) :
    ∀ᶠ z in 𝓝 w, z ∈ Icc (D.lo η s) (G.high s) → z ∈ Icc (D.lo η t) (G.high t) := by
  have hh (i : I) : ∀ᶠ z in 𝓝 w, D.lo η s i ≤ z i → D.lo η t i ≤ z i := by
    rcases ((B.bounds ht).1 i).eq_or_lt with he | h
    · have he' := B.shared_floor ht i he.symm s hs
      rw [← he',he]
      exact Eventually.of_forall (fun _ h => h)
    filter_upwards [((continuous_apply i).tendsto w).eventually (eventually_gt_nhds h)]
      with z hz _
    exact hz.le
  filter_upwards [eventually_all.mpr hh] with z hz ha
  exact ⟨fun i => hz i (ha.1 i),ha.2⟩

include p

theorem poles_local (hs : s ∈ C) (ht : t ∈ C) (h₁ : X s ≠ Y s) (h₂ : X t ≠ Y t) :
    ∀ᶠ z in 𝓝 w, (z ∈ X s ↔ z ∈ X t) ∧ (z ∈ Y s ↔ z ∈ Y t) := by
  have he := B.agree hs ht
  filter_upwards [(p s hs).signs h₁, (p t ht).signs h₂,
    B.box_local hs ht, B.box_local ht hs, he, (show fderiv ℝ (V s) =ᶠ[𝓝 w] fderiv ℝ (V t) from he.fderiv)] with z hz hz' h h' hv hd
  have hb : z ∈ below (V s) (D.lo η s) (G.high s) b ↔
      z ∈ below (V t) (D.lo η t) (G.high t) b :=
    and_congr ⟨h,h'⟩ (by simp only [Set.mem_ofPred, hv])
  simp only [hz.1,hz.2,hz'.1,hz'.2,hb,hd, and_self]

omit p in
private theorem perturb_label {l : I → ℝ} {M : Set (I → ℝ)} (t : S)
    (hm : M ∈ parts (below (V t) (D.lo η t) (G.high t) b)) (hl : l ∈ M) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (fun i => (1-δ)*l i + δ*G.B) ∈ M ∧
        ∀ i, D.lo η t i < (1-δ)*l i + δ*G.B ∧ (1-δ)*l i + δ*G.B < G.high t i := by
  let f (δ : ℝ) (i : I) := (1-δ)*l i + δ*G.B
  have hf : Tendsto f (𝓝[>] 0) (𝓝 l) := by
    have hc : Continuous f := continuous_pi fun i => by unfold f; fun_prop
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ha := eventually_nhdsWithin_iff.mp
    (show ∀ᶠ z in 𝓝[Icc (D.lo η t) (G.high t)] l, z ∈ M from
      part_nhds (B.land.potential.smooth t).continuous hm hl)
  have hb := (part_subset hm hl).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hf.eventually ha] with δ hd hd' hx
  have hp : 0 < δ := hd
  have hq : 0 < 1-δ := sub_pos.mpr hd'
  have hu (i : I) : D.lo η t i < f δ i ∧ f δ i < G.high t i := by
    have h₁ : D.lo η t i < G.B := by
      unfold Data.lo
      linarith only [B.land.small.1, (abs_le.mp (D.bound t i)).2]
    have h₂ : G.B < G.high t i := by unfold high; linarith
    unfold f
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (hb.1 i) hq.le, mul_lt_mul_of_pos_left h₁ hp]
    · linarith only [mul_le_mul_of_nonneg_left (hb.2 i) hq.le, mul_lt_mul_of_pos_left h₂ hp]
  exact ⟨hx ⟨fun i => (hu i).1.le,fun i => (hu i).2.le⟩,hu⟩

/-- A common interior perturbation preserves every controller's strict
ordering and the exact coordinates where the two poles agree. -/
theorem representatives {U : Set (I → ℝ)} (hU : U ∈ 𝓝 w) :
    ∃ x ∈ U, ∃ y ∈ U, (∀ t ∈ C, x ∈ X t ∧ y ∈ Y t ∧ ∀ i,
      (D.lo η t i < x i ∧ x i < G.high t i) ∧ (D.lo η t i < y i ∧ y i < G.high t i)) ∧
      ∀ k, (x k < y k ↔ e k < 0) ∧ (y k < x k ↔ 0 < e k) := by
  have hc : Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun r : ℝ => r • e) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hU
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, w + r • e ∈ W := by
    simpa using (hc.const_add w).eventually (ho.eventually_mem (show w + 0 ∈ W by simpa))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, w - r • e ∈ W := by
    simpa using (hc.const_sub w).eventually (ho.eventually_mem (show w - 0 ∈ W by simpa))
  have h₃ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ C, w + r • e ∈ X t ∧ w - r • e ∈ Y t :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht => (p t ht).rays
  obtain ⟨r, hr, hx, hy, hxy⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
    self_mem_nhdsWithin).and (h₁.and (h₂.and h₃))).exists
  let f (l : I → ℝ) (δ : ℝ) (i : I) := (1-δ)*l i + δ*G.B
  have near (l : I → ℝ) (hl : l ∈ W) : ∀ᶠ δ in 𝓝[>] 0, f l δ ∈ W := by
    have h : Continuous (f l) := continuous_pi fun i => by unfold f; fun_prop
    have h' : f l 0 = l := by simp [f]
    exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (ho.eventually_mem (h'.symm ▸ hl))
  let x := f (w + r • e)
  let y := f (w - r • e)
  have pert : ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ C, x δ ∈ X t ∧ y δ ∈ Y t ∧ ∀ i,
      (D.lo η t i < x δ i ∧ x δ i < G.high t i) ∧
      (D.lo η t i < y δ i ∧ y δ i < G.high t i) := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    filter_upwards [B.perturb_label t (p t ht).plus (hxy t ht).1,
      B.perturb_label t (p t ht).minus (hxy t ht).2] with δ h₄ h₅
    exact ⟨h₄.1,h₅.1,fun i => ⟨h₄.2 i,h₅.2 i⟩⟩
  obtain ⟨δ,hδ,ha,hb,hc'⟩ :=
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 from mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)).and ((near _ hx).and ((near _ hy).and pert))).exists
  refine ⟨x δ,hW ha,y δ,hW hb,hc',fun k => ?_⟩
  have hpos := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (sub_pos.mpr hδ)) hr
  have he : x δ k - y δ k = 2 * (1-δ) * r * e k := by
    simp only [x,y,f,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  constructor
  · rw [← mul_lt_mul_iff_right₀ hpos (b := e k), mul_zero]
    constructor <;> intro hh <;> linarith only [he,hh]
  · rw [← mul_lt_mul_iff_right₀ hpos (b := 0), mul_zero]
    constructor <;> intro hh <;> linarith only [he,hh]

#print axioms branches
#print axioms representatives
end UE.Game.Block
