import UniformEquilibrium.TopGuardianGame

/-! Selection of a safe row with nonnegative discounted residuals.
The selection works for all sufficiently small perturbations of the
reference test that retain a nonnegative best response for each player. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

namespace Row
variable (R : Row G m c C s)

theorem selection (hc : ∀ t ∈ C, m t = c) (hs : s ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : I → Joint A s → ℝ,
      (∀ i z, ∃ d, 0 ≤ (play i z d).mean (f i)) →
      (∀ i a, |f i a - reference G m c s i a| ≤ δ) →
      ∃ x : Mix A s, Internal R.k R.D x ∧ Good G m C 0 s (baseline R.a R.k x) ∧
        ∀ i, 0 ≤ (joint (baseline R.a R.k x)).mean (f i) := by
  obtain ⟨u,hu,exc,out⟩ := R.margin
  let T : Frame A s := ⟨R.k,R.a,R.D,reference G m c s R.k,fun h => R.neutral hc h R.k⟩
  let B := ∑ a, |reference G m c s R.k a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |reference G m c s R.k a| ≤ B :=
    single_le_sum (f := fun z => |reference G m c s R.k z|) (fun _ _ => abs_nonneg _)
      (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B hu
  let δ := min (u/8) (q.p*u/4)
  have hp := q.pos
  have du : δ ≤ u / 8 := min_le_left _ _
  have dq : δ ≤ q.p * u / 4 := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro f h hf
  obtain ⟨x,hx⟩ := eqSet_nonempty (T.game_cont q u (f R.k))
  have close : T.Close q u (f R.k) x := by
    intro H j d
    exact (hybrid_close q _ x H j d hB hb (hf R.k)).trans (by linarith only [du,hq])
  have hi := T.internal hu hx (h R.k) exc close
  have small : (joint (baseline R.a R.k x)).mean (f R.k) < q.p * (u/2) := by
    have hh := (abs_le.mp (mean_dist (joint (baseline R.a R.k x)) (hf R.k))).2
    rw [R.neutral hc hi] at hh
    linarith only [hh,dq,mul_pos hp hu]
  have protect := T.protective hu hx hi close small (h R.k)
  have strict := out x hi protect
  refine ⟨x,hi,R.good hc hs hi (fun j hj d hd =>
    (strict j hj d hd).trans (neg_lt_zero.mpr hu)),?_⟩
  intro i
  by_cases hn : i = R.k
  · subst i
    exact (T.controller hx (h R.k)).1.trans
      (T.reduction hu hx hi close _ (notMem_erase _ _))
  obtain ⟨d,hd⟩ := h i (baseline R.a R.k x)
  by_cases he : d = R.a i
  · rwa [he,unchanged _ _ _ hn] at hd
  have le := (abs_le.mp (mean_dist (play i (baseline R.a R.k x) d) (hf i))).2
  linarith only [le,du,hu,hd,strict i hn d he]

#print axioms selection
end Row
end UE.Game.Guardian
