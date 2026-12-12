import UniformEquilibrium.TopGuardianPlay

/-! A controller maximizes a perturbed reward against independent
admixtures of the opponents' choices. The opponents seek a violation
of the protective inequality, paying a fixed charge for each alternative. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {s : S}

/-- A controller and a set of actions at which its reference payoff is zero. -/
structure Frame (A : S → I → Type) [∀ t i, Fintype (A t i)] (s : S) where
  k : I
  a : Joint A s
  D : Finset (A s k)
  g : Joint A s → ℝ
  neutral : ∀ {x : Mix A s}, Internal k D x → (joint (baseline a k x)).mean g = 0

namespace Frame
variable (R : Frame A s) (q : Rate) (u : ℝ) (f : Joint A s → ℝ)

def Y (x : Mix A s) (H : Finset I) := hybrid q (baseline R.a R.k x) x H

def game : Score A s := fun x j d =>
  if j = R.k then (play j (R.Y q x (univ.erase R.k)) d).mean f
  else if d = R.a j then 0
  else -(play j (baseline R.a R.k x) d).mean R.g - u

theorem game_cont : Continuous (R.game q u f) := by
  refine continuous_pi fun j => continuous_pi fun d => ?_
  by_cases hj : j = R.k
  · simp only [game,hj,↓reduceIte]
    exact (continuous_play_mean _ _ _).comp
      (hybrid_cont q _ (baseline_cont R.a R.k) (univ.erase R.k))
  by_cases hd : d = R.a j
  · simp only [game,hj,hd,↓reduceIte]
    exact continuous_const
  simp only [game,hj,hd,↓reduceIte]
  exact ((continuous_play_mean _ _ _).comp (baseline_cont _ _)).neg.sub continuous_const

variable {q u f} {x : Mix A s}
def Close (q : Rate) (u : ℝ) (f : Joint A s → ℝ) (x : Mix A s) :=
  ∀ (H : Finset I) (j : I) (d : A s j),
    |(play j (R.Y q x H) d).mean f -
      (play j (baseline R.a R.k x) d).mean R.g| ≤ u/4

theorem controller (hx : x ∈ eqSet (R.game q u f))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f) :
    0 ≤ (joint (R.Y q x (univ.erase R.k))).mean f ∧
    ∀ d, 0 < (x R.k).mass d → 0 ≤ (play R.k (R.Y q x (univ.erase R.k)) d).mean f := by
  obtain ⟨d,hd⟩ := h (R.Y q x (univ.erase R.k))
  have best (a : A s R.k) (ha : 0 < (x R.k).mass a) :
      0 ≤ (play R.k (R.Y q x (univ.erase R.k)) a).mean f := by
    have le := hx R.k a ha d
    simp only [game,↓reduceIte] at le
    exact hd.trans le
  refine ⟨?_,best⟩
  rw [disintegrate R.k,show R.Y q x (univ.erase R.k) R.k = x R.k by
    simp [Y,hybrid,baseline_own]]
  exact ((x R.k).const 0).symm.le.trans (Law.mono_support _ best)

theorem internal (hu : 0 < u) (hx : x ∈ eqSet (R.game q u f))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f)
    (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < -u)
    (close : R.Close q u f x) : Internal R.k R.D x := by
  intro d hd
  by_contra hn
  have cmp := (abs_le.mp (close (univ.erase R.k) R.k d)).2
  rw [at_corner] at cmp
  linarith only [hu,cmp,(R.controller hx h).2 d hd,exc d hn]

/-- Every opponent action that is actually offered as a change lowers
the controller's payoff, even after an arbitrary subset of other changes. -/
theorem penalty (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x)
    (H : Finset I) (j : I) (hj : j ≠ R.k) (hj' : j ∉ H) (d : A s j)
    (hd : 0 < (x j).mass d) (hd' : d ≠ R.a j) :
    (play j (R.Y q x H) d).mean f ≤ (joint (R.Y q x H)).mean f - u/2 := by
  have alt := hx j d hd (R.a j)
  simp only [game,hj,hd',↓reduceIte] at alt
  have ref := (abs_le.mp (close H j (R.a j))).1
  have eq : play j (R.Y q x H) (R.a j) = joint (R.Y q x H) := by
    have hj0 : R.Y q x H j = Discounted.pure (R.a j) := by
      simp only [Y,hybrid,hj',↓reduceIte,baseline_other _ _ _ _ hj]
    unfold play
    rw [← hj0,Function.update_eq_self]
  rw [eq,unchanged _ _ _ hj,R.neutral hi] at ref
  linarith only [ref,alt,(abs_le.mp (close H j d)).2]

theorem reduction (hu : 0 < u)
    (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x) (H : Finset I) (hk : R.k ∉ H) :
    (joint (R.Y q x H)).mean f ≤ (joint (baseline R.a R.k x)).mean f := by
  induction H using Finset.induction_on with
  | empty =>
    have eq : R.Y q x ∅ = baseline R.a R.k x := by funext j; simp [Y,hybrid]
    rw [eq]
  | @insert j H hj ih =>
    have ne : j ≠ R.k := fun e => hk (e ▸ mem_insert_self _ _)
    have cmp : (x j).mean (fun d => (play j (R.Y q x H) d).mean f) ≤
        (joint (R.Y q x H)).mean f := by
      refine (Law.mono_support _ ?_).trans (Law.const _ _).le
      intro d hd
      by_cases h : d = R.a j
      · have hj0 : R.Y q x H j = Discounted.pure d := by
          simp [Y,hybrid,hj,h,baseline_other _ _ _ _ ne]
        unfold play
        rw [← hj0,Function.update_eq_self]
      exact (R.penalty hx hi close H j ne hj d hd h).trans (by linarith)
    rw [Y,hybrid_step _ _ _ _ j hj]
    apply le_trans _ (ih (fun h => hk (mem_insert_of_mem h)))
    have hh := mul_le_mul_of_nonneg_left cmp q.pos.le
    unfold Y at hh ⊢
    linarith only [hh]

theorem protective (hu : 0 < u)
    (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x)
    (small : (joint (baseline R.a R.k x)).mean f < q.p * (u/2))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f) :
    Protect R.a R.k x R.g u := by
  intro j hj d
  by_cases hd : d = R.a j
  · rw [hd,unchanged _ _ _ hj,R.neutral hi]
    linarith
  by_cases hp : 0 < (x j).mass (R.a j)
  · have cmp := hx j (R.a j) hp d
    simp only [game,hj,hd,↓reduceIte] at cmp
    linarith only [cmp]
  let H := (univ.erase R.k).erase j
  have hj' : j ∉ H := notMem_erase _ _
  have hk : R.k ∉ H := fun h => (notMem_erase _ _) ((mem_erase.mp h).2)
  have he : insert j H = univ.erase R.k := insert_erase (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have cmp : (x j).mean (fun a => (play j (R.Y q x H) a).mean f) ≤
      (joint (R.Y q x H)).mean f - u/2 := by
    refine (Law.mono_support _ ?_).trans (Law.const _ _).le
    intro a ha
    exact R.penalty hx hi close H j hj hj' a ha (fun e => hp (e ▸ ha))
  have low := (R.controller hx h).1
  rw [← he,Y,hybrid_step _ _ _ _ j hj'] at low
  have step := mul_le_mul_of_nonneg_left cmp q.pos.le
  have le := R.reduction hu hx hi close H hk
  unfold Y at step le
  linarith only [step,low,small,le]

#print axioms protective
end Frame
end UE.Game.Guardian
