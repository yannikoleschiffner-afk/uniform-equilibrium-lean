import UniformEquilibrium.TopGuardianGame

/-! When a controller reaches its floor, keep only the actions
with targets on the same floor. There is a distribution on those
actions protecting against every one-opponent deviation. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}

namespace Frame
variable (R : Frame A s)

/-- Existence for each small relaxation of the constraints. -/
theorem relaxed (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean R.g)
    {u : ℝ} (hu : 0 < u) (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < -u) :
    ∃ x : Mix A s, Internal R.k R.D x ∧ Protect R.a R.k x R.g u := by
  let B := ∑ a, |R.g a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |R.g a| ≤ B :=
    single_le_sum (f := fun z => |R.g z|) (fun _ _ => abs_nonneg _) (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B hu
  obtain ⟨x,hx⟩ := eqSet_nonempty (R.game_cont q u R.g)
  have close : R.Close q u R.g x := fun H j d =>
    (hybrid_bound q _ x H j d _ B hB hb).trans (by linarith only [hu,hq])
  have hi := R.internal hu hx best exc close
  have sm : (joint (baseline R.a R.k x)).mean R.g < q.p * (u/2) := by
    rw [R.neutral hi]
    exact mul_pos q.pos (by positivity)
  exact ⟨x,hi,R.protective hu hx hi close sm best⟩

theorem feasible (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean R.g)
    (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < 0) :
    ∃ x : Mix A s, Internal R.k R.D x ∧ Protect R.a R.k x R.g 0 := by
  by_contra hn
  let P (u : ℝ) (x : Mix A s) := Internal R.k R.D x → ¬ Protect R.a R.k x R.g u
  have ev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set (Mix A s)), P u x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := P) ?_
    intro x _
    by_cases hi : Internal R.k R.D x
    · have hp : ¬ Protect R.a R.k x R.g 0 := fun h => hn ⟨x,hi,h⟩
      unfold Protect at hp
      push Not at hp
      obtain ⟨j,hj,d,hd⟩ := hp
      have cont : Continuous (fun z : ℝ × Mix A s =>
          (play j (baseline R.a R.k z.2) d).mean R.g + z.1) :=
        ((continuous_play_mean j _ d).comp ((baseline_cont R.a R.k).comp continuous_snd)).add
          continuous_fst
      have h := cont.continuousAt (x := (0,x))
      filter_upwards [h.eventually (gt_mem_nhds (by simpa using hd))] with z hz _ hh
      exact (hh _ hj d).not_gt (by linarith only [hz])
    unfold Internal at hi
    push Not at hi
    obtain ⟨d,hp,hd⟩ := hi
    have h := ((continuous_mass d).comp ((continuous_apply R.k).comp
      (continuous_snd (X := ℝ) (Y := Mix A s)))).continuousAt (x := (0,x))
    filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz hi'
    exact (hd (hi' d hz)).elim
  have outside : ∀ᶠ n in atTop, ∀ d ∉ R.D,
      R.g (Function.update R.a R.k d) < -scale n := by
    refine eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ R.D
    · exact Eventually.of_forall fun _ h => (h hd).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show R.g (Function.update R.a R.k d) < -(0:ℝ)
        by simpa using exc d hd))).mono fun _ h _ => h
  obtain ⟨n,h1,h2⟩ := (outside.and (scale_limit.eventually ev)).exists
  obtain ⟨x,hi,hp⟩ := R.relaxed best (scale_pos n) h1
  exact h2 x (Set.mem_univ _) hi hp

end Frame

variable [Fintype S] {G : Game A} {m : S → I → ℝ} {c : I → ℝ}

theorem guaranteed (hm : Converges G m) {i : I} (hs : m s i = c i) (z : Mix A s) :
    ∃ d, 0 ≤ (play i z d).mean (reference G m c s i) := by
  obtain ⟨a,ha⟩ := (row_of_tendsto G i (hm i) s).2 z
  rw [hs] at ha
  exact ⟨a,by unfold reference; rw [Law.sub,Law.const]; exact sub_nonneg.mpr ha⟩

theorem controller_contact (hm : Converges G m) (a : Joint A s) (k : I)
    (hs : m s k = c k) (D : Finset (A s k))
    (keep : ∀ d ∈ D, reference G m c s k (Function.update a k d) = 0)
    (exc : ∀ d ∉ D, reference G m c s k (Function.update a k d) < 0) :
    ∃ x : Mix A s, Internal k D x ∧ Protect a k x (reference G m c s k) 0 := by
  let R : Frame A s := ⟨k,a,D,reference G m c s k,by
    intro x hi
    rw [baseline_mean]
    exact ((x k).congr_support fun d hd => keep d (hi d hd)).trans ((x k).const _)⟩
  exact R.feasible (guaranteed hm hs) exc

#print axioms controller_contact
end UE.Game.Guardian
