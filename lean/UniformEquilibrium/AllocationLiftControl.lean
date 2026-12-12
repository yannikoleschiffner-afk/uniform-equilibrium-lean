import UniformEquilibrium.NestedBasic
import UniformEquilibrium.AllocationCompletion
import UniformEquilibrium.TopGuardianMotion

/-! At a pending saddle every lower-face player has a single action
which can keep the process within the incoming obstruction. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} 
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {C : Finset S} {Y : S → Set (I → ℝ)} {x : Mix A s}
variable {α : I → ℝ} {i j : I} {d : A s i}
open Guardian

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem approach (h : Completion D η V a U H W Y) (hs : s ∈ H) : w ∈ closure (Y s) := by
  have act := F.unsolved s hs
  exact (F.pending s hs).approach ((h.tuple s).2 act)
    (closure_minimal (h.subset s) (part_closed ((F.event.upper s).2 act)
      (through_closed (F.land.potential.smooth s).continuous _ _ _)))

theorem downslope (h : Completion D η V a U H W Y) (hs : s ∈ H) :
    ∃ e, Down D η V s w e := by
  have stat := F.stat s hs
  have bs := F.box hs
  rw [Data.box_eq] at bs
  rcases F.land.generic.birth_or_negative (F.land.potential.smooth s) bs stat with
    hm | ⟨e,he,hn⟩
  · obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (F.approach h hs) _ hm
    have hb := part_subset ((h.tuple s).2 (F.unsolved s hs)) hz'
    have lt : V s z < V s w := (show V s z < a from hb.2).trans_eq (F.level s hs).symm
    exact (lt.not_gt (hz hb.1 (fun eq => lt.ne (congrArg (V s) eq)))).elim
  exact ⟨e,stat,he,hn⟩

end Phase
namespace Region
variable (reg : Region D η c V C w)
include reg

omit [∀ s i, Nonempty (A s i)] in
theorem safe_unique (hs : s ∈ C) (hx : G.Admits D.m α η C x) (le : α ≤ w)
    (down : Down D η V s w e) {j : I} (hw : w j = D.lo η s j) {d : A s j}
    (st : G.Stays C (Function.update x j (Discounted.pure d))) : x j = Discounted.pure d := by
  obtain ⟨z, _⟩ := (joint x).some_mass
  let a : Joint A s := Function.update z j d
  have eq : a j = d := Function.update_self _ _ _
  have stay' : G.Stays C (Function.update x j (Discounted.pure (a j))) := by rwa [eq]
  have near : ∀ᶠ n in atTop, ∀ i d, G.ordinary s D.m (tremble x a {j} n) i d ≤ w i + 3*η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    have lim := ((continuous_play_mean i
      (fun z : Joint A s => (G.move s z).mean (fun t => D.m t i)) b).tendsto x).comp
      (tremble_limit x a {j})
    exact lim.eventually (ge_mem_nhds ((hx.2 i b).trans_lt (by linarith only [reg.land.small.1,le i])))
  obtain ⟨n, pn, sn⟩ := ((eventually_gt_atTop 0).and near).exists
  have ad : G.Admits D.m w (3*η) C (tremble x a {j} n) :=
    ⟨hx.1.mix_one a j stay' n,sn⟩
  have hp : 0 < (tremble x a {j} n j).mass d := by
    simpa [tremble,eq] using blend_pos (x j) (a j) n
  have he : e j = 0 := down.tangent j fun mem => (Morse.mem_free.mp mem).1.ne hw.symm
  have hm := reg.zero_coordinate hs ad down j he d hp
  simp only [tremble,Finset.mem_singleton,↓reduceIte,eq,blend,Discounted.pure,mul_one] at hm
  have pn' : 0 < (n : ℝ) := by exact_mod_cast pn
  field_simp at hm
  exact law_one (mul_left_cancel₀ pn'.ne' (show (n:ℝ) * (x j).mass d = (n:ℝ) * 1 by linarith))

theorem face_protected (hs : s ∈ C) (hx : G.Admits D.m α η C x) (le : α ≤ w)
    (down : Down D η V s w e) (hw : w j = D.lo η s j)
    (strict : ∀ b, ¬ G.Stays C (Function.update x j (Discounted.pure b)) →
      G.ordinary s D.m x j b < D.m s j) (hi : i ≠ j) (d : A s i) :
    0 ≤ (play i x d).mean (reference G D.m (ceiling w η) s j) := by
  obtain ⟨b,hb⟩ := (x j).some_mass
  have st : G.Stays C (Function.update x j (Discounted.pure b)) :=
    Top.hazard_closed (Nested.chance_zero hx.1 j b hb).le
  have fix := reg.safe_unique hs hx le down hw st
  have eq : D.m s j = ceiling w η j := by rw [ceiling,hw,Data.lo,sub_add_cancel]
  have low : (joint x).mean (reference G D.m (ceiling w η) s j) ≤ 0 := by
    unfold reference
    rw [Law.sub,Law.const,← transition_mean]
    exact sub_nonpos.mpr (((transition G x).mono_support fun t ht =>
      sub_le_iff_le_add.mp ((reg.box t (hx.1 t ht) j).1)).trans (Law.const _ _).le)
  refine one_change b x _ (guaranteed (D.floors.converges D.caps) eq) fix ?_ low i hi d
  intro z hz
  have out : ¬ G.Stays C (Function.update x j (Discounted.pure z)) := by
    intro hh
    have he := fix.symm.trans (reg.safe_unique hs hx le down hw hh)
    have h1 := congrArg (fun p : Law (A s j) => p.mass z) he
    simp [Discounted.pure,hz] at h1
  unfold reference
  rw [Law.sub,Law.const]
  exact sub_neg.mpr ((strict _ out).trans_eq eq)

#print axioms face_protected
end Region
end UE.Game
