import UniformEquilibrium.Ordinary

/-!
The maximum principle for ordinary equilibrium outputs. Equality at
a positive height forces every successor of positive probability to
be unresolved, at that height, and to have precisely the output label.
-/
noncomputable section
namespace UE
open Finset
namespace Law
variable {T : Type} [Fintype T]

theorem some_mass (p : Law T) : ∃ t, 0 < p.mass t := by
  by_contra! h
  have he := sum_nonpos (s := univ) (fun d _ => h d)
  rw [p.total] at he
  norm_num at he

theorem at_ceiling (p : Law T) {f : T → ℝ} {a : ℝ} (h : a ≤ p.mean f)
    (hu : ∀ t, 0 < p.mass t → f t ≤ a) (t : T) (ht : 0 < p.mass t) : f t = a := by
  have hp (s : T) (_ : s ∈ univ) : 0 ≤ p.mass s * (a - f s) := by
    rcases (p.pos s).eq_or_lt with he | hs
    · simp [← he]
    exact mul_nonneg hs.le (sub_nonneg.mpr (hu s hs))
  have hs : p.mean (fun s => a - f s) ≤ 0 := by
    rw [sub, const]
    exact sub_nonpos.mpr h
  have hx := (single_le_sum hp (mem_univ t)).trans hs
  exact le_antisymm (hu t ht) (sub_nonpos.mp (nonpos_of_mul_nonpos_right hx ht))

theorem below (p : Law T) {f : T → ℝ} {a : ℝ} (hu : ∀ t, 0 < p.mass t → f t < a) :
    p.mean f < a := by
  by_contra! h
  obtain ⟨t, ht⟩ := p.some_mass
  exact (hu t ht).ne (p.at_ceiling h (fun u ho => (hu u ho).le) t ht)

end Law

namespace Game
open Discounted Index Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S}

omit [DecidableEq I] in
theorem sq_pos (u : I → ℝ) : 0 ≤ sq u := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] in
theorem sq_eq_zero {u : I → ℝ} (h : sq u ≤ 0) : u = 0 := by
  funext i
  have hi : u i ^ 2 ≤ 0 :=
    (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

variable {η c : ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {u : S → I → ℝ} {D : G.Data} {a : ℝ}

theorem Potential.ordinary (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u)) :
    V s (G.output u x) ≤ (transition G x).mean
      (fun t => G.live V t (u t) - c * (G.killed t + sq (u t - G.output u x))) := by
  rw [Law.sub, Law.smul, transition_mean, transition_mean, le_sub_iff_add_le]
  exact hV.drop s x _ _ (hu.feasible hη lη hx)

theorem Potential.strict (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u))
    (ha : 0 < a) (h : ∀ t, ¬ G.Statewise t → V t (u t) < a) :
    V s (G.output u x) < a := by
  refine (hV.ordinary hη lη hu hx).trans_lt (Law.below _ ?_)
  intro t _
  have kp : 0 ≤ G.killed t := by unfold killed; split <;> norm_num
  have hl : G.live V t (u t) < a := by
    unfold live
    split
    · exact ha
    · exact h t ‹_›
  exact lt_of_le_of_lt (sub_le_self _
    (mul_nonneg hV.positive.le (add_nonneg kp (sq_pos _)))) hl

theorem Potential.closed (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u))
    (ha : 0 < a) (h : ∀ t, ¬ G.Statewise t → V t (u t) ≤ a) :
    V s (G.output u x) ≤ a ∧
    (a ≤ V s (G.output u x) → ∀ t, 0 < (transition G x).mass t →
      ¬ G.Statewise t ∧ V t (u t) = a ∧ u t = G.output u x) := by
  let f := fun t => G.live V t (u t) - c * (G.killed t + sq (u t - G.output u x))
  have hl (t) : G.live V t (u t) ≤ a := by
    unfold live
    split
    · exact ha.le
    · exact h t ‹_›
  have kp (t) : 0 ≤ G.killed t := by unfold killed; split <;> norm_num
  have hf (t) : f t ≤ G.live V t (u t) :=
    sub_le_self _ (mul_nonneg hV.positive.le (add_nonneg (kp t) (sq_pos _)))
  have cap (t) : f t ≤ a := (hf t).trans (hl t)
  have bd := hV.ordinary hη lη hu hx
  refine ⟨bd.trans (((transition G x).mono cap).trans_eq ((transition G x).const _)), ?_⟩
  intro hy t ht
  have eq : f t = a := (transition G x).at_ceiling (hy.trans bd) (fun v _ => cap v) t ht
  have top := le_antisymm (hl t) (eq.ge.trans (hf t))
  have nt : ¬ G.Statewise t := by
    intro hs
    simp only [live, hs, ↓reduceIte] at top
    exact ha.ne top
  have vanish : c * (G.killed t + sq (u t - G.output u x)) ≤ 0 := by
    dsimp only [f] at eq
    linarith only [eq, top]
  have zero := nonpos_of_mul_nonpos_right vanish hV.positive
  exact ⟨nt, by simpa [live, nt] using top,
    sub_eq_zero.mp (sq_eq_zero (by linarith only [zero, kp t]))⟩

#print axioms Potential.closed
end Game
end UE
