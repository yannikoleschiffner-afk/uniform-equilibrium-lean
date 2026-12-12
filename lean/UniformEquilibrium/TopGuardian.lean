import UniformEquilibrium.TopValues
import UniformEquilibrium.TopTilt
import UniformEquilibrium.Index

/-! A row with one controller. The opponents use their designated
actions. Any supported controller distribution protecting against each
one-opponent change must give the other players strict outside tests. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

def reference (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (s : S) (i : I) (z : Joint A s) :=
  (G.move s z).mean (fun t => m t i) - c i

def baseline (a : Joint A s) (k : I) (x : Mix A s) : Mix A s :=
  Function.update (fun j => Discounted.pure (a j)) k (x k)

def Internal (k : I) (D : Finset (A s k)) (x : Mix A s) :=
  ∀ d, 0 < (x k).mass d → d ∈ D

def Protect (a : Joint A s) (k : I) (x : Mix A s) (g : Joint A s → ℝ) (u : ℝ) :=
  ∀ j, j ≠ k → ∀ d, -u ≤ (play j (baseline a k x) d).mean g

structure Row (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (s : S) where
  k : I
  a : Joint A s
  D : Finset (A s k)
  stay : ∀ d ∈ D, ∀ t, 0 < (G.move s (Function.update a k d)).mass t → t ∈ C
  excluded : ∀ d ∉ D, reference G m c s k (Function.update a k d) < 0
  strict : ∀ x : Mix A s, Internal k D x → Protect a k x (reference G m c s k) 0 →
    ∀ j, j ≠ k → ∀ d, d ≠ a j →
      (play j (baseline a k x) d).mean (reference G m c s j) < 0

section
omit [Fintype S]

omit [Fintype I] in
theorem baseline_cont (a : Joint A s) (k : I) : Continuous (baseline a k) :=
  continuous_const.update k (continuous_apply k)

omit [Fintype I] in
theorem baseline_other (a : Joint A s) (k : I) (x : Mix A s) (j : I) (h : j ≠ k) :
    baseline a k x j = Discounted.pure (a j) := Function.update_of_ne h _ _

omit [Fintype I] in
theorem baseline_own (a : Joint A s) (k : I) (x : Mix A s) :
    baseline a k x k = x k := Function.update_self _ _ _

theorem at_corner (a : Joint A s) (k : I) (x : Mix A s) (d : A s k) (f : Joint A s → ℝ) :
    (play k (baseline a k x) d).mean f = f (Function.update a k d) := by
  refine (Law.congr_support _ ?_).trans (Law.const _ _)
  intro z hz
  have eq : z = Function.update a k d := by
    funext j
    by_cases hj : j = k
    · subst j
      rw [Function.update_self]
      exact (play_pos hz).1
    rw [Function.update_of_ne hj]
    have hp := (play_pos hz).2 j hj
    rw [baseline_other a k x j hj] at hp
    by_contra hn
    simp [Discounted.pure,hn] at hp
  rw [eq]

theorem baseline_mean (a : Joint A s) (k : I) (x : Mix A s) (f : Joint A s → ℝ) :
    (joint (baseline a k x)).mean f = (x k).mean (fun d => f (Function.update a k d)) := by
  rw [disintegrate k]
  simp only [at_corner,baseline_own]

theorem unchanged (a : Joint A s) (k : I) (x : Mix A s) {j : I} (hj : j ≠ k) :
    play j (baseline a k x) (a j) = joint (baseline a k x) := by
  unfold play
  rw [← baseline_other a k x j hj,Function.update_eq_self]

end

namespace Row
variable (R : Row G m c C s)

theorem stays {x : Mix A s} (hx : Internal R.k R.D x) :
    ∀ t, 0 < (transition G (baseline R.a R.k x)).mass t → t ∈ C := by
  intro t ht
  by_contra hn
  change 0 < (joint (baseline R.a R.k x)).mean _ at ht
  rw [baseline_mean] at ht
  exact ht.not_ge (((x R.k).mono_support (g := fun _ => 0) fun d hd =>
    le_of_not_gt fun h => hn (R.stay d (hx d hd) t h)).trans ((x R.k).const 0).le)

theorem neutral (hc : ∀ t ∈ C, m t = c) {x : Mix A s} (hx : Internal R.k R.D x)
    (i : I) : (joint (baseline R.a R.k x)).mean (reference G m c s i) = 0 := by
  unfold reference
  rw [Law.sub,Law.const,← transition_mean,sub_eq_zero]
  exact ((transition G _).congr_support
    (fun t ht => congrFun (hc t (R.stays hx t ht)) i)).trans (Law.const _ _)

theorem good (hc : ∀ t ∈ C, m t = c) (hs : s ∈ C)
    {x : Mix A s} (hx : Internal R.k R.D x)
    (h : ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < 0) :
    Good G m C 0 s (baseline R.a R.k x) := by
  refine ⟨?_,R.stays hx⟩
  intro j d
  rw [hc _ hs,add_zero]
  suffices hh : (play j (baseline R.a R.k x) d).mean (reference G m c s j) ≤ 0 by
    unfold reference at hh
    rw [Law.sub,Law.const] at hh
    exact sub_nonpos.mp hh
  by_cases hj : j = R.k
  · subst j
    rw [at_corner]
    by_cases hd : d ∈ R.D
    · unfold reference
      exact sub_nonpos.mpr (((G.move _ _).congr_support
        (fun t ht => congrFun (hc t (R.stay _ hd t ht)) R.k)).trans (Law.const _ _)).le
    exact (R.excluded _ hd).le
  by_cases hd : d = R.a j
  · rw [hd,unchanged _ _ _ hj,R.neutral hc hx]
  exact (h _ hj d hd).le

theorem margin :
    ∃ u : ℝ, 0 < u ∧
      (∀ d ∉ R.D, reference G m c s R.k (Function.update R.a R.k d) < -u) ∧
      ∀ x : Mix A s, Internal R.k R.D x →
        Protect R.a R.k x (reference G m c s R.k) u →
        ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
          (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -u := by
  have first : ∀ᶠ n in atTop, ∀ d ∉ R.D,
      reference G m c s R.k (Function.update R.a R.k d) < -scale n := by
    refine eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ R.D
    · exact Eventually.of_forall fun _ h => (h hd).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show reference G m c s R.k (Function.update R.a R.k d) < -(0:ℝ)
        by simpa using R.excluded d hd))).mono fun _ h _ => h
  have other : ∀ᶠ n in atTop, ∀ x : Mix A s, Internal R.k R.D x →
      Protect R.a R.k x (reference G m c s R.k) (scale n) →
      ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -scale n := by
    let cond (u : ℝ) (x : Mix A s) :=
      Internal R.k R.D x → Protect R.a R.k x (reference G m c s R.k) u →
      ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -u
    have hc (j : I) (d : A s j) (i : I) :
        Continuous (fun z : ℝ × Mix A s => (play j (baseline R.a R.k z.2) d).mean
          (reference G m c s i) + z.1) :=
      ((continuous_play_mean j _ d).comp ((baseline_cont R.a R.k).comp continuous_snd)).add
        continuous_fst
    have ev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set (Mix A s)), cond u x := by
      refine isCompact_univ.eventually_forall_of_forall_eventually (P := cond) ?_
      intro x _
      by_cases hi : Internal R.k R.D x
      · by_cases hp : Protect R.a R.k x (reference G m c s R.k) 0
        · have hh : ∀ᶠ z : ℝ × Mix A s in 𝓝 (0,x), ∀ j, ∀ d : A s j,
              j ≠ R.k → d ≠ R.a j →
              (play j (baseline R.a R.k z.2) d).mean (reference G m c s j) < -z.1 := by
            refine eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
            by_cases hj : j ≠ R.k ∧ d ≠ R.a j
            · have h := (hc j d j).continuousAt (x := (0,x))
              filter_upwards [h.eventually (gt_mem_nhds
                (by simpa using R.strict x hi hp j hj.1 d hj.2))] with z hz _ _
              linarith only [hz]
            exact Eventually.of_forall fun _ h h' => (hj ⟨h,h'⟩).elim
          exact hh.mono fun _ h _ _ j hj d hd => h j d hj hd
        unfold Protect at hp
        push Not at hp
        obtain ⟨j,hj,d,hd⟩ := hp
        have h := (hc j d R.k).continuousAt (x := (0,x))
        filter_upwards [h.eventually (gt_mem_nhds (by simpa using hd))] with z hz _ hh
        exact ((hh _ hj d).not_gt (by linarith only [hz])).elim
      unfold Internal at hi
      push Not at hi
      obtain ⟨d,hp,hd⟩ := hi
      have h := ((continuous_mass d).comp ((continuous_apply R.k).comp
        (continuous_snd (X := ℝ) (Y := Mix A s)))).continuousAt (x := (0,x))
      filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz hi'
      exact (hd (hi' d hz)).elim
    exact (scale_limit.eventually ev).mono fun n h x => h x (Set.mem_univ _)
  obtain ⟨n,h1,h2⟩ := (first.and other).exists
  exact ⟨scale n,scale_pos n,h1,h2⟩


#print axioms margin
end Row
end UE.Game.Guardian
