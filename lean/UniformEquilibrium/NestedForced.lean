import UniformEquilibrium.NestedIndex

/-! Conditional evaluation under a fixed set of pure changes. Only
a singleton change can contribute a nontrivial density factor. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Device
variable {T : Device I S} {m : S → I → ℝ} {k : I}

def switchInc (T : Device I S) (G : Game A) (x : Mix A s) (k : I) (d : A s k) :
    I → S → ℝ := Function.update T.low k (T.inc G x k d)

theorem forced_mean (T : Device I S) (G : Game A) (x y : Mix A s)
    (f : I → S → ℝ) (u : I → ℝ)
    (hf : ∀ a, 0 < (joint y).mass a → ∀ i, T.inc G x i (a i) = f i)
    (hu : ∀ a, 0 < (joint y).mass a → ∀ i, (∏ j, T.density G x i j (a j)) = u i) :
    (joint y).mean (T.F G s x) =
      ∑ i, T.w i * u i * (transition G y).mean (f i) := by
  let g (i : I) (a : Joint A s) := (G.move s a).mean (f i)
  have he (a : Joint A s) (ha : 0 < (joint y).mass a) :
      T.F G s x a = ∑ i, T.w i * u i * g i a := by
    refine sum_congr rfl fun i _ => ?_
    rw [hu a ha,hf a ha,← mul_assoc]
  rw [(joint y).congr_support he,mean_linear (joint y) univ (fun i => T.w i * u i) g]
  exact sum_congr rfl fun i _ => congrArg (T.w i * u i * ·) (transition_mean y (f i)).symm

namespace Sound
variable (h : T.Sound m η α C)
include h

theorem plain {i : I} {d : A s i} (hx : G.Stays C x) (hd : chance G C x i d = 0) :
    T.inc G x i d = T.low i ∧ ∀ j, T.density G x j i d = 1 := by
  have he : T.risk G x i d ≤ 0 := ((G.response x i d).mono (h.ray i)).trans_eq hd
  constructor
  · funext t
    rw [inc,ramp_zero (half_pos T.pos) (he.trans (half_pos T.pos).le),interp_zero]
  intro j
  rw [density,h.normal hx,factor,ramp_zero T.pos (he.trans T.pos.le),interp_zero,div_one]

theorem joint_value (ex : G.MinimalExit C x a J q ρ) (multi : ∀ i, J ≠ {i}) :
    (joint (force x a J)).mean (T.F G s x) =
      ∑ i, T.w i * (transition G (force x a J)).mean (T.low i) := by
  have zero (z : Joint A s) (hz : 0 < (joint (force x a J)).mass z) (i : I) :
      chance G C x i (z i) = 0 := by
    have hi := action_of_pos hz i
    by_cases hm : i ∈ J
    · have he : z i = a i := by
        by_contra hn
        simp [force,hm,Discounted.pure,hn] at hi
      have sub := singleton_subset_iff.mpr hm
      rw [he,chance_forced]
      exact hazard_zero (ex.stay {i} ⟨sub, fun hv => multi i (Subset.antisymm hv sub)⟩)
    exact chance_zero ex.base i _ (by simpa [force,hm] using hi)
  rw [forced_mean T G x (force x a J) T.low (fun _ => 1)
    (fun z hz i => (h.plain ex.base (zero z hz i)).1)
    (fun z hz i => prod_eq_one fun j _ => (h.plain ex.base (zero z hz j)).2 i)]
  simp only [mul_one]

theorem single_value (hx : G.Stays C x) (k : I) (d : A s k) :
    (play k x d).mean (T.F G s x) =
      ∑ i, T.w i * T.factor G x i k d *
        (G.response x k d).mean (T.switchInc G x k d i) := by
  let y := Function.update x k (Discounted.pure d)
  have same (a : Joint A s) (ha : 0 < (joint y).mass a) (j : I) (hj : j ≠ k) :
      chance G C x j (a j) = 0 :=
    chance_zero hx j _ (by simpa [y,hj] using action_of_pos ha j)
  refine T.forced_mean G x y (T.switchInc G x k d) (fun i => T.factor G x i k d) ?_ ?_
  · intro a ha i
    by_cases hi : i = k
    · subst i
      rw [switchInc,Function.update_self,(supported_play (i := k) (x := x) (d := d) ha).1]
    rw [switchInc,Function.update_of_ne hi]
    exact (h.plain hx (same a ha _ hi)).1
  intro a ha i
  rw [← mul_prod_erase _ _ (mem_univ k)]
  have he : (∏ j ∈ univ.erase k, T.density G x i j (a j)) = 1 :=
    prod_eq_one fun j hj => (h.plain hx (same a ha j (mem_erase.mp hj).1)).2 i
  rw [he,mul_one,density,h.normal hx,div_one,(supported_play (i := k) (x := x) (d := d) ha).1]

#print axioms joint_value
#print axioms single_value
end Sound
end Device
end UE.Game.Nested
