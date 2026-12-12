import UniformEquilibrium.NestedRaw

/-! The two rows of the weighted test, applied to all minimal
departures and all indifferent unilateral changes. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

theorem negative_ramp {e a b : ℝ} (hr : 0 < r)
    (low : e ≤ 2*r → a < 0) (high : r ≤ e → b < 0) :
    interp (ramp r e) a b < 0 := by
  rcases le_total e r with he | he
  · rw [ramp_zero hr he,interp_zero]
    exact low (by linarith)
  rcases le_total (2*r) e with hl | hl
  · rw [ramp_one hr hl,interp_one]
    exact high he
  exact lt_of_le_of_lt (interp_le (ramp_mem _ _) (le_max_left _ _) (le_max_right _ _))
    (max_lt (low hl) (high he))

namespace Scheme
variable {L : Scheme I S}
variable (h : L.Correct m η α C) (hr : 0 < r) (hb : 0 < b)
    (low : L.book.Low G m η α C r b) (hs : s ∈ C)
include h hr hb low hs

theorem joint_test (ex : G.MinimalExit C x a J q ρ)
    (hx : x ∈ (L.game r hr).Z G C s) (multi : ∀ i, J ≠ {i}) :
    (joint (force x a J)).mean ((L.game r hr).F G s x) < 0 := by
  have sound := h.sound hr
  have small (i : I) (hi : i ∈ J) : chance G L.book.root x i (a i) ≤ 2*r := by
    have sub := singleton_subset_iff.mpr hi
    have he : chance G C x i (a i) = 0 := by
      rw [chance_forced]
      exact hazard_zero (ex.stay {i} ⟨sub,fun hv => multi i (Subset.antisymm hv sub)⟩)
    have le : chance G L.book.root x i (a i) ≤ chance G C x i (a i) :=
      (G.response x i (a i)).mono (fun t => (h.ray i t).1.trans (h.ray i t).2)
    exact le.trans (he.trans_le (by positivity))
  rw [sound.joint_value ex multi]
  let f (i : I) := (transition G (force x a J)).mean (L.low i)
  change ∑ i, L.costs r i * f i < 0
  rw [costs_sum]
  have ok : L.book.Allows (transition G (force x a J)) r f :=
    fun i hi => h.base r i hi _
  refine (low s hs x (sound.safe hx) a J ex.stay small f ok).trans_lt ?_
  rw [hazard_eq ex.exit]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ex.positive

theorem single_test (high : L.High G m η α C g M) (hM : 0 ≤ M) (size : L.Large r g M)
    (ex : G.MinimalExit C x a {k} q ρ) (hx : x ∈ (L.game r hr).Z G C s)
    (best : ∀ d, (L.game r hr).score G s x k d ≤ (L.game r hr).score G s x k (a k)) :
    (joint (force x a {k})).mean ((L.game r hr).F G s x) < 0 := by
  let d := a k
  let T := L.game r hr
  let p := G.response x k d
  let f (i : I) := p.mean (T.switchInc G x k d i)
  let e := p.mean (L.ray k)
  have sound := h.sound hr
  have safe := sound.safe hx
  rw [force_one]
  change (play k x d).mean (T.F G s x) < 0
  rw [sound.single_value safe.1 k d]
  change ∑ i, L.costs r i * interp (ramp r e) 1 (T.ratio i k) * f i < 0
  rw [factor_sum]
  refine negative_ramp hr ?_ ?_
  · intro le
    have small (i : I) (hi : i ∈ ({k} : Finset I)) :
        chance G L.book.root x i (a i) ≤ 2*r := by
      obtain rfl := mem_singleton.mp hi
      exact (p.mono (fun t => (h.ray _ t).1)).trans le
    have hf : L.book.Allows (transition G (force x a {k})) r f := by
      rw [force_one]
      exact h.allows hr G x k d
    refine (low s hs x safe a {k} ex.stay small f hf).trans_lt ?_
    rw [hazard_eq ex.exit]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ex.positive
  intro le
  have eq : T.inc G x k d = L.high k := by
    funext t
    change interp (ramp (r/2) e) (L.low k t) (L.high k t) = _
    rw [ramp_one (half_pos hr) (by linarith),interp_one]
  have indifferent := sound.indifferent hx best
  change p.mean (T.inc G x k d) = 0 at indifferent
  rw [eq] at indifferent
  have hf : f = L.pay k p := by
    funext i
    unfold f Device.switchInc
    rw [eq]
    rfl
  rw [hf]
  exact (high s hs x safe k d (hr.trans_le le) indifferent).strict hM size le

theorem test (high : L.High G m η α C g M) (hM : 0 ≤ M) (size : L.Large r g M) :
    (L.game r hr).Tested G C s := by
  intro x hx a J q ρ ex _ best
  by_cases hJ : ∃ k, J = {k}
  · obtain ⟨k,rfl⟩ := hJ
    exact single_test h hr hb low hs high hM size ex hx (best k (mem_singleton_self _))
  exact joint_test h hr hb low hs ex hx (not_exists.mp hJ)

omit hr hb low hs in
theorem tested (valid : L.book.Valid G m η α C)
    (high : L.High G m η α C g M) (hg : 0 < g) (hM : 0 ≤ M) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ s ∈ C, (L.game r hr).Tested G C s := by
  obtain ⟨b,hb,hb'⟩ := valid
  filter_upwards [hb',L.large hg M] with r lo size
  exact fun hr _ hs => test h hr hb lo hs high hM size

#print axioms tested
end Scheme
end UE.Game.Nested
