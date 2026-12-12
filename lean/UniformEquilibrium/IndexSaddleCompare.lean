import UniformEquilibrium.IndexSaddleEstimate

noncomputable section
namespace UE.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

def replace (T : Device I S) (G : Game A) (z : Mix A s) (k : I) (J : Finset I)
    (y : Mix A s) (i : I) := if i = k then z i else if i ∈ J then T.tilt G y k i else z i

theorem cont_replace (T : Device I S) (G : Game A) (z : Mix A s) (k : I) (J : Finset I) :
    Continuous (replace T G z k J) := by
  refine continuous_pi fun i => ?_
  unfold replace
  split
  · exact continuous_const
  split
  · exact (continuous_apply i).comp ((Device.varies_const T).tilt G continuous_id k)
  exact continuous_const

namespace Wall
variable (W : Wall G C s M)
include W

theorem comparison (h : T.Sound m η α C)
    (hx : x ∈ rectangle M) (hz : z ∈ rectangle M)
    {k : I} (hc : Controls M k) {f : Joint A s → ℝ}
    (hzero : (joint z).mean f = 0)
    (hprotect : ∀ i, i ≠ k → ∀ d, 0 ≤ (play i z d).mean f) (J : Finset I) :
    Lower (𝓝 x) (hazard G C) (fun y => (joint (replace T G z k J y)).mean f) := by
  induction J using Finset.induction_on with
  | empty =>
    have eq (y) : replace T G z k ∅ y = z := by funext i; simp [replace]
    simp only [eq,hzero]
    exact Lower.zero (fun _ => hazard_nonneg _)
  | @insert i J hi ih =>
    by_cases hki : i = k
    · subst i
      have eq (y) : replace T G z k (insert k J) y = replace T G z k J y := by
        funext j
        by_cases he : j = k <;> simp [replace,he]
      simpa only [eq] using ih
    let P := replace T G z k J
    have eqx : P x = z := by
      funext j
      by_cases hj : j = k
      · simp [P,replace,hj]
      have he : x j = z j := by
        apply mass_injective
        funext b
        have hg (d r) (hd : 0 < (x j).mass d) (hr : 0 < (z j).mass r) : d = r :=
          hc.single j hj (hx _ _ hd) (hz _ _ hr)
        obtain ⟨d,hd⟩ := (x j).some_mass
        obtain ⟨r,hr⟩ := (z j).some_mass
        have h₁ := ((x j).congr_support (f := fun c => if c = b then (1:ℝ) else 0)
          (g := fun _ => if r = b then 1 else 0) (fun c h => by rw [hg c r h hr])).trans
            ((x j).const _)
        have h₂ := ((z j).congr_support (f := fun c => if c = b then (1:ℝ) else 0)
          (g := fun _ => if d = b then 1 else 0) (fun c h => by rw [← hg d c hd h])).trans
            ((z j).const _)
        rw [hg d r hd hr] at h₂
        simpa [Law.mean] using h₁.trans h₂.symm
      simp [P,replace,hj,h.untilted (W.stays hx) k,he]
    let B (y : Mix A s) := (joint (P y)).mean f
    let V (d : A s i) (y : Mix A s) := (play i (P y) d).mean f
    let D (d : A s i) (y : Mix A s) := T.density G y k i d * (V d y - B y)
    have hc' := cont_replace T G z k J
    have hD (d) : Lower (𝓝 x) (hazard G C) (fun y : Mix A s => (y i).mass d * D d y) := by
      by_cases hd : d ∈ M i
      · have he (y) : V d y = B y := by
          unfold B
          rw [disintegrate i]
          symm
          refine ((P y i).congr_support (g := fun _ => V d y) ?_).trans (Law.const _ _)
          intro b hb
          have hp : P y i = z i := by simp [P,replace,hki,hi]
          rw [hp] at hb
          rw [hc.single i hki (hz _ _ hb) hd]
        simp only [D,he,sub_self,mul_zero]
        exact Lower.zero (fun _ => hazard_nonneg _)
      refine W.small (v := id) continuous_id hx hd ?_ ?_
      · exact ((Device.varies_const T).density G continuous_id k i d).mul
          (((continuous_play_mean i f d).comp hc').sub ((continuous_joint_mean f).comp hc'))
      have hh := div_pos (T.factor_pos G x k i d) (T.normal_pos G x k i)
      simp only [D,V,B,eqx,hzero,sub_zero]
      exact mul_nonneg hh.le (hprotect i hki d)
    have eq (y : Mix A s) :
        (joint (replace T G z k (insert i J) y)).mean f =
          B y + ∑ d, (y i).mass d * D d y := by
      let p := replace T G z k (insert i J) y
      have hp : p i = T.tilt G y k i := by simp [p,replace,hki]
      have hq (j) (hj : j ≠ i) : p j = P y j := by simp [p,P,replace,hj]
      have hh : ∑ d, (y i).mass d * D d y =
          (T.tilt G y k i).mean (fun d => V d y - B y) := by
        simp only [Law.mean,D,Device.tilt,mul_assoc]
      rw [hh,Law.sub,Law.const,add_sub_cancel,disintegrate i p,hp]
      exact Law.congr_support _ fun d _ => by rw [play_congr i hq]
    simp only [eq]
    exact ih.add (Lower.sum (fun _ => hazard_nonneg _) univ (F := fun d y =>
      (y i).mass d * D d y) (fun d _ => hD d))


theorem compare_allowed (h : T.Sound m η α C) (hx : x ∈ rectangle M)
    (hz : Allowed G m (ceiling α η) s M z) (hs : s ∈ C)
    (k : I) (hk : 1 < (M k).card) (hw : T.w k ≠ 0) :
    Lower (𝓝 x) (hazard G C) (fun y => (z k).mean (T.score G s y k)) := by
  let f := reference G m (ceiling α η) s k
  have hc : Controls M k := fun j hj hj' => hj (W.unique j k hj' hk)
  have he : (joint z).mean f = 0 := by
    refine ((joint z).congr_support (g := fun _ => 0) ?_).trans (Law.const _ _)
    intro a ha
    have stay := W.stay a (fun i => hz.1 _ _ (supported_coord ha i))
    have hh := ((G.move s a).congr_support (f := fun t => m t k)
      (g := fun _ => α k + η) (fun t ht => h.tight k hw t (stay t ht))).trans
        ((G.move s a).const _)
    exact sub_eq_zero.mpr hh
  have hh := W.comparison h hx hz.1 hc he (hz.2 k hk (h.tight k hw s hs)) Finset.univ
  refine hh.mono (Eventually.of_forall fun y => ?_)
  rw [disintegrate k]
  have hr : replace T G z k univ y k = z k := by simp [replace]
  rw [hr]
  refine Law.mono _ fun d => ?_
  rw [play_congr k (z := T.tilt G y k) (fun j hj => by simp [replace,hj])]
  unfold f reference
  rw [Law.sub,Law.const]
  exact h.dominates G y k d

#print axioms compare_allowed
end Wall
end UE.Game.Saddle
