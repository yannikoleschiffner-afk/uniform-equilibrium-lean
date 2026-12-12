import UniformEquilibrium.Allocation
import UniformEquilibrium.NestedIncomingWeak

/-! Strict exterior witnesses from strict tests at cofinally many cutoffs.
In the small-hazard case a single reachable contact can be moved
strictly down in the coordinate of the deviating player. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

open Guardian Morse
variable {r a c : ℝ} {M : ∀ i, Finset (A s i)} {V : S → (I → ℝ) → ℝ}
variable {i : I} {d : A s i} {u : S → I → ℝ}

theorem interior_excess (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hu : ∀ t ∉ C, u t ∈ U t) (hn : excess G C α u x i d < 0) :
    ∃ v, Exterior D η U C v ∧ excess G C α v x i d < 0 := by
  let Z (t : S) := {w : I → ℝ | t ∉ C → (G.Statewise t → w = D.v t) ∧
    (¬ G.Statewise t → w ∈ U t ∧ w ∈ interior (D.box η t))}
  have hc : u ∈ closure (Set.univ.pi Z) := by
    rw [closure_pi_set]
    intro t _
    by_cases ht : t ∈ C
    · exact subset_closure (fun h => (h ht).elim)
    by_cases hs : G.Statewise t
    · have he := hu t ht
      rw [(tu t).1 hs] at he
      exact subset_closure (fun _ => ⟨fun _ => he,fun h => (h hs).elim⟩)
    refine mem_closure_iff_nhds.mpr ?_
    intro N hN
    obtain ⟨z,hz,hN',hz'⟩ := land.interior_label ((tu t).2 hs) (subset_closure (hu t ht)) hN
    exact ⟨z,hN',fun _ => ⟨fun h => (hs h).elim,fun _ => ⟨hz,hz'⟩⟩⟩
  have he : Continuous (fun v => excess G C α v x i d) := by
    refine cont_mean continuous_const ?_
    intro t
    by_cases ht : t ∈ C
    · simp only [ht,↓reduceIte]
      exact continuous_const
    simp only [ht,↓reduceIte]
    fun_prop
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hc _ (he.continuousAt.eventually (gt_mem_nhds hn))
  exact ⟨v,fun t ht => hv' t (Set.mem_univ _) ht,hv⟩

namespace Incoming

def base (scope : I → Finset S) (label : I → S → I → ℝ) (y : I → I → ℝ)
    (i : I) (t : S) := if t ∈ scope i then y i else label i t

variable (h : Incoming D η U α C L scope label y)
include h

theorem mem (tu : D.Tuple η V a U) (i : I) (t : S) (ht : t ∉ C) :
    base scope label y i t ∈ U t := by
  unfold base
  split
  · exact h.point i t ‹_› ht
  next hn =>
    by_cases hs : G.Statewise t
    · rw [(tu t).1 hs]
      exact ((h.ext i t hn).1 hs)
    exact ((h.ext i t hn).2 hs).1

theorem base_excess (x : Mix A s) (i : I) (d : A s i) :
    excess G C α (base scope label y i) x i d = (G.response x i d).mean (L.high i) := by
  apply Law.congr_support
  intro t _
  rw [h.high,base]
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht,ite_eq_left (h.sub i ht)]
  rw [ite_eq_right ht]
  split
  · rw [h.owner,sub_self]
  rfl

theorem off (hx : G.Stays C x) (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hn : ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ hr, (L.game r hr).score G s x i d < 0) :
    ∃ v, Exterior D η U C v ∧ excess G C α v x i d < 0 := by
  rcases lt_or_ge 0 (chance G (scope i) x i d) with hp | hz
  · obtain ⟨r,⟨hr,hn'⟩,hl⟩ := (hn.and_eventually (eventually_lt_nhds hp |>.filter_mono
      nhdsWithin_le_nhds)).exists
    refine interior_excess land tu (h.mem tu i) ?_
    rwa [h.base_excess,← h.upper hx hr hl.le]
  obtain ⟨r,hr,hn'⟩ := hn.exists
  rw [h.lower hx hr hz] at hn'
  let p := G.response x i d
  have st : G.Stays (scope i) (Function.update x i (Discounted.pure d)) := hazard_closed hz
  obtain ⟨t,ht,hl⟩ : ∃ t, 0 < p.mass t ∧ L.low i t < 0 := by
    by_contra! hle
    exact hn'.not_ge ((p.const 0).symm.le.trans (p.mono_support hle))
  have hs := st t ht
  have hout : t ∉ C := fun hit => hl.ne (h.ok.vanish i t hit).1
  have hi : i ∈ L.book.members := by
    by_contra hi
    rw [h.free i hi,h.high,ite_eq_left hs] at hl
    exact lt_irrefl _ hl
  rw [h.low i hi] at hl
  have hw : D.lo η t i < y i i := by rw [h.owner]; exact sub_neg.mp hl
  obtain ⟨z,hz',hl',_⟩ := land.decrease_label ((tu t).2 (h.unresolved i t hs hout))
    (h.point i t hs hout) hw
  rw [h.owner] at hl'
  let v := Function.update (base scope label y i) t z
  refine interior_excess (u := v) land tu ?_ ?_
  · intro j hj
    by_cases he : j = t
    · subst j
      simpa only [v,Function.update_self] using hz'
    rw [show v j = _ from Function.update_of_ne he _ _]
    exact h.mem tu i j hj
  apply Finset.sum_neg'
  · intro j _
    rcases (p.pos j).eq_or_lt with he | hp
    · change p.mass j * _ ≤ _
      rw [← he,zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos hp.le ?_
    dsimp only
    split
    · exact le_rfl
    apply sub_nonpos.mpr
    by_cases he : j = t
    · subst j
      simpa only [v,Function.update_self] using hl'.le
    rw [show v j = _ from Function.update_of_ne he _ _,base,ite_eq_left (st j hp),h.owner]
  refine ⟨t,mem_univ _,mul_neg_of_pos_of_neg ht ?_⟩
  simpa only [hout,↓reduceIte,v,Function.update_self] using (sub_neg.mpr hl')

theorem strict (hx : G.Stays C x) (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hn : ∃ᶠ r in 𝓝[>] (0:ℝ), ∃ hr, Saddle.Strict (L.game r hr) G s M x) :
    Guardian.Strict D η U α C s M x := by
  intro i d hd
  refine h.off hx land tu (hn.mono ?_)
  rintro r ⟨hr,h'⟩
  exact ⟨hr,h' i d hd⟩

#print axioms strict
end Incoming
end UE.Game.Nested
