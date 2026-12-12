import UniformEquilibrium.IndexSaddlePerturb

/-! The local zero-exit index at a saddle rectangle. First raise all
outside scores to obtain a strict test. Then pull the varying player's
internal mixture toward an arbitrary prescribed protective distribution. -/
noncomputable section
namespace UE.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

def Strict (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → T.score G s x i d < 0

def localSet (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) :=
  eqSet (T.score G s) ∩ rectangle M

variable [∀ s i, Nonempty (A s i)]

def localIndex (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) :=
  ind (T.score G s) (localSet T G s M)

namespace Wall
variable (W : Wall G C s M)
include W

omit [∀ s i, Nonempty (A s i)] in
theorem local_eq : localSet T G s M = T.Z G C s ∩ rectangle M := by
  ext x
  exact ⟨fun hx => ⟨⟨hx.1,hazard_zero (W.stays hx.2)⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩

theorem stability (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (p : Bool) (z : Mix A s) (hz : p = true → Allowed G D.m (ceiling α η) s M z) :
    Isolated (T.score G s) (localSet T G s M) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ind (perturb (T.score G s) M z p t)
      (eqSet (perturb (T.score G s) M z p t) ∩ rectangle M) = localIndex T G s M := by
  let f := perturb (T.score G s) M z p
  have zero : f 0 = T.score G s := by funext x i d; simp [f,perturb]
  have hc : Continuous (fun q : ℝ × Mix A s => f q.1 q.2) :=
    continuous_perturb (T.continuous_score G s)
  have he : ∀ x ∈ eqSet (f 0) ∩ rectangle M, ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x),
      q.2 ∈ eqSet (f q.1) → q.2 ∈ rectangle M := by
    intro x hx
    rw [zero] at hx
    have hz' : x ∈ T.Z G C s := ⟨hx.1,hazard_zero (W.stays hx.2)⟩
    obtain ⟨b,ξ,hb,hξ,hlo⟩ := loss
    have hsmall : ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x), 2 * |q.1| < ξ :=
      (continuous_const.mul continuous_fst.abs).continuousAt.eventually
        (gt_mem_nhds (show (2:ℝ) * |((0,x) : ℝ × Mix A s).1| < ξ by simpa))
    filter_upwards [hsmall,W.weighted h hx.2 hs hz _ (half_pos hb),
      continuous_snd.continuousAt.eventually (hlo x hz'),
      continuous_snd.continuousAt.eventually (W.confined hx.2)] with q hξ' hw hl hc' hq
    have hle := hl (fun i d hp e => (near_best hq i d hp e).trans
      (add_le_add_right hξ'.le _))
    exact hc' (le_antisymm (by nlinarith only [(hw hq).trans hle,hb]) (hazard_nonneg _))
  have hr := ind_slice hc (rectangle_closed M) he
  rw [zero] at hr
  exact hr

set_option maxHeartbeats 320000

theorem first (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hn : localIndex T G s M ≠ 0) : ∃ x ∈ rectangle M, Saddle.Strict T G s M x := by
  have he : (localSet T G s M).Nonempty := by
    by_contra hem
    exact hn (by rw [localIndex,Set.not_nonempty_iff_eq_empty.mp hem,
      ind_empty (T.continuous_score G s)])
  obtain ⟨z,_⟩ := he
  obtain ⟨t,ht,hi⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((W.stability h loss hs false z (by simp)).2.filter_mono nhdsWithin_le_nhds)).exists
  have cp : Continuous (fun x : Mix A s => (t,x)) := continuous_const.prodMk continuous_id
  have hc := (continuous_perturb (M := M) (z := z) (p := false)
    (T.continuous_score G s)).comp cp
  simp only [Function.comp_def] at hc
  have ne : (eqSet (perturb (T.score G s) M z false t) ∩ rectangle M).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem,ind_empty hc] at hi
    exact hn hi.symm
  obtain ⟨x,hx,hM⟩ := ne
  refine ⟨x,hM,fun i d hd => ?_⟩
  obtain ⟨b,hb⟩ := (x i).some_mass
  have hh := hx i b hb d
  simp [perturb,bonus,hM i b hb,hd,W.internal h hM i b (hM i b hb),abs_of_pos ht] at hh
  linarith

theorem exists_allowed (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hn : localIndex T G s M ≠ 0) : ∃ z, Allowed G D.m (ceiling α η) s M z := by
  obtain ⟨x,hx,hstrict⟩ := W.first h loss hs hn
  have cont : Contact G D.m (ceiling α η) C s M := by
    refine ⟨box,W.unique,W.stay,x,hx,fun i d hd => ?_⟩
    have hh := (h.dominates G x i d).trans_lt (hstrict i d hd)
    rw [h.untilted (W.stays hx) i] at hh
    unfold reference
    rw [Law.sub,Law.const]
    exact hh
  by_cases hk : ∃ k, 1 < (M k).card ∧ D.m s k = ceiling α η k
  · obtain ⟨k,hk,ht⟩ := hk
    have ctrl : Controls M k := fun j hj hh => hj (W.unique j k hh hk)
    obtain ⟨a,ha⟩ := (joint x).some_mass
    have hm' : ∀ i, a i ∈ M i := fun i => hx _ _ (supported_coord ha i)
    obtain ⟨y,hy,hp⟩ := cont.protect hm ctrl hm' ht
    have hy' : y ∈ rectangle M := fun i d hd => (mem_filter.mp (hy i d hd)).1
    refine ⟨y,hy',fun j hj _ => ?_⟩
    obtain rfl := W.unique j k hj hk
    unfold Protect at hp
    rwa [ctrl.baseline_eq hm' hy',neg_zero] at hp
  exact ⟨x,hx,fun k h1 h2 => (hk ⟨k,h1,h2⟩).elim⟩


omit W [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem single_mass {i : I} (hx : x ∈ rectangle M) (hz : z ∈ rectangle M)
    (hi : ¬ 1 < (M i).card) (d : A s i) : (x i).mass d = (z i).mass d := by
  obtain ⟨b,hb⟩ := (x i).some_mass
  have he (y : Mix A s) (hy : y ∈ rectangle M) :
      (y i).mean (fun e => if e = d then (1:ℝ) else 0) = (if b = d then 1 else 0) := by
    refine ((y i).congr_support (g := fun _ => if b = d then (1:ℝ) else 0) ?_).trans (Law.const _ _)
    intro e hp
    have eq : e = b := by_contra fun hn =>
      hi (Finset.one_lt_card.mpr ⟨_,hy i e hp,_,hx i b hb,hn⟩)
    rw [eq]
  simpa [Law.mean] using (he _ hx).trans (he _ hz).symm

theorem classify (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hz : Allowed G D.m (ceiling α η) s M z) :
    localIndex T G s M = if Saddle.Strict T G s M z then 1 else 0 := by
  let f := perturb (T.score G s) M z true
  have hc : Continuous (fun q : ℝ × Mix A s => f q.1 q.2) :=
    continuous_perturb (T.continuous_score G s)
  have hc' (t) : Continuous (f t) := by
    have cp : Continuous (fun x : Mix A s => (t,x)) := continuous_const.prodMk continuous_id
    have hr := hc.comp cp
    simp only [Function.comp_def] at hr
    exact hr
  have hi (t : ℝ) (x) (hx : x ∈ rectangle M) (i) (d) (hd : d ∈ M i) :
      f t x i d = |t| * ((z i).mass d - (x i).mass d) := by
    by_cases hcard : 1 < (M i).card
    · simp [f,perturb,bonus,hd,hcard,W.internal h hx i d hd]
    simp [f,perturb,bonus,hd,hcard,W.internal h hx i d hd,single_mass hx hz.1 hcard d]
  have hidx : ∀ᶠ t in 𝓝[>] (0:ℝ), ind (f t) (eqSet (f t) ∩ rectangle M) = localIndex T G s M :=
    (W.stability h loss hs true z (fun _ => hz)).2.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  split
  · next ht =>
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i d, d ∉ M i → f t z i d < 0 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
      have hg : Continuous (fun t => f t z i d) :=
        (continuous_apply d).comp ((continuous_apply i).comp
          (hc.comp (continuous_id.prodMk continuous_const)))
      have zero : f 0 z i d < 0 := by simpa [f,perturb] using ht i d hd
      exact (hg.continuousAt.eventually (gt_mem_nhds zero)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,he,hsmall⟩ := (hpos.and (hidx.and he)).exists
    rw [← he]
    exact pull_index (hc' t) (abs_pos.mpr ht.ne') hz.1 (hi t) hsmall
  next hn =>
    obtain ⟨t,ht,he⟩ := (hpos.and hidx).exists
    have hem : eqSet (f t) ∩ rectangle M = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hm⟩
      obtain rfl := pull_unique (abs_pos.mpr ht.ne') hz.1 hm hx (hi t _ hm)
      apply hn
      intro i d hd
      obtain ⟨b,hb⟩ := (x i).some_mass
      have hh := hx i b hb d
      rw [hi t x hm i b (hm _ _ hb)] at hh
      simp only [f,perturb,bonus,hd,↓reduceIte,mul_one,sub_self,mul_zero] at hh
      linarith only [hh,abs_pos.mpr ht.ne']
    rw [← he,hem,ind_empty (hc' t)]

theorem index (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i) :
    localIndex T G s M = 0 ∨
      localIndex T G s M = 1 ∧ (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict T G s M z := by
  by_cases hn : localIndex T G s M = 0
  · exact Or.inl hn
  obtain ⟨z,hz⟩ := W.exists_allowed h loss hs hm box hn
  have he (y) (hy : Allowed G D.m (ceiling α η) s M y) : Saddle.Strict T G s M y := by
    by_contra hh
    exact hn (by rw [W.classify h loss hs hy,ite_eq_right hh])
  exact Or.inr ⟨by rw [W.classify h loss hs hz,ite_eq_left (he _ hz)],⟨z,hz⟩,he⟩

#print axioms classify
#print axioms index
end Wall
end UE.Game.Saddle
