import UniformEquilibrium.NestedCharge

/-! At an equilibrium staying in the parent class, the new player's
maximum score is nonnegative. Every positive charge therefore eliminates
all transitions to a deleted state. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

variable [∀ s i, Nonempty (A s i)]

namespace Cut
variable (h : L.Cut G D.m η α C B g k) (hs : s ∈ B) (hr : 0 < r)
include h hr

omit [∀ s i, Nonempty (A s i)] in
theorem scores (s : S) (l : S → ℝ) :
    ((L.replace k l).game r hr).score G s = ((L.add C k l).game r hr).score G s :=
  Device.score_eq G rfl rfl rfl rfl (h.ratio hr l)

include hs

theorem shrink {v : Segment} (hv : v ≠ startPoint)
    (hx : x ∈ eqSet (((L.add C k (stage D.m η α C k v)).game r hr).score G s))
    (st : G.Stays C x) : G.Stays B x := by
  let l := stage D.m η α C k v
  let R := (L.add C k l).game r hr
  let E := (L.replace k l).game r hr
  have he : E.score G s = R.score G s := h.scores hr s l
  obtain ⟨d,hd⟩ := (row_of_tendsto G k ((D.floors.converges D.caps) k) s).2 (R.tilt G x k)
  rw [(h.keep s (h.sub hs)).mp hs] at hd
  have hn : 0 ≤ (x k).mean (E.score G s x k) := by
    rw [he]
    exact (sub_nonneg.mpr hd).trans
      (((h.correct v).sound hr).dominates G x k d |>.trans ((eqSet_iff _ _).mp hx k d))
  have eq : E.tilt G x k = x := (h.toCorrect.sound hr).untilted st k
  rw [← E.score_expect G x k,eq] at hn
  have le : 0 ≤ (transition G x).mean l := by
    rw [transition_mean]
    refine hn.trans_eq (Law.congr_support _ ?_)
    intro a ha
    have low : E.risk G x k (a k) ≤ 0 :=
      (h.toCorrect.sound hr).on_support st k _ (action_of_pos ha k)
    have el : E.inc G x k (a k) = l := by
      funext t
      rw [Device.inc,ramp_zero (half_pos E.pos) (low.trans (half_pos E.pos).le),interp_zero]
      exact congrFun (Function.update_self k l L.low) t
    rw [el]
  have neg (t : S) (ht : t ∈ C) (hb : t ∉ B) : l t < 0 := by
    simp only [l,stage,segment,initialScore,ht,↓reduceIte,interp,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (segment_positive hv) (h.negative t ht hb)
  have nonpos (t : S) (ht : 0 < (transition G x).mass t) : l t ≤ 0 := by
    by_cases hm : t ∈ B
    · have hz := ((h.correct v).vanish k t hm).1
      simp only [add,replace,Function.update_self] at hz
      exact hz.le
    exact (neg t (st t ht) hm).le
  intro t ht
  by_contra hb
  exact (neg t (st t ht) hb).ne ((transition G x).at_ceiling le nonpos t ht)

omit h hs hr [∀ s i, Nonempty (A s i)] [Fintype I] [Fintype S] in
theorem families (L : Scheme I S) (k : I) (C : Finset S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) :
    Family (fun z => L.replace k (stage m η α C k z)) ∧
    Family (fun z => L.add C k (stage m η α C k z)) := by
  have lo (i : I) (t : S) :
      Continuous (fun z => Function.update L.low k (stage m η α C k z) i t) := by
    by_cases he : i = k
    · subst i
      simp only [Function.update_self,stage,segment]
      exact cont_interp continuous_subtypeVal continuous_const continuous_const
    simp only [Function.update_of_ne he]
    exact continuous_const
  have ce : Family (fun z => L.replace k (stage m η α C k z)) :=
    ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),lo,
      fun i t => continuous_const (y := L.high i t),fun i t => continuous_const (y := L.ray i t),
      fun i j => continuous_const (y := L.row i j)⟩
  refine ⟨ce,fun _ _ => rfl,?_,ce.seed,lo,ce.high,ce.ray,ce.row⟩
  intro v z i
  by_cases hi : i = k
  · subst i
    simp only [add,Account.extend,Function.update_self]
  simp only [add,Account.extend,Function.update_of_ne hi]

omit hr in
theorem transfer (carry : L.Carries G C s n) :
    (L.add C k (delta D.m η α k)).Carries G B s n := by
  apply (h.prepared hs carry).transfer
  let E (v : Segment) := L.replace k (stage D.m η α C k v)
  let R (v : Segment) := L.add C k (stage D.m η α C k v)
  have old : E startPoint = L.replace k (initialScore D.m η α C k) := by
    unfold E stage startPoint
    rw [segment_zero]
  have new : R endPoint = L.add C k (delta D.m η α k) := by
    unfold R stage endPoint
    rw [segment_one]
  rw [← old,← new]
  have ready : (E startPoint).Ready G D.m η α C g := old.symm ▸ h.prepare
  filter_upwards [ready.passes (h.sub hs),h.uniform hs] with r ho hn
  intro hr
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨ce,ct⟩ := families L k C D.m η α
  apply Device.contract (k := k) (ct.fixed hr) (ce.fixed hr) h.sub hs
    (fun v => h.scores hr s _) (ready.toCorrect.sound hr) (fun v => (h.correct v).sound hr)
    (ho hr) (hn hr) _ _ (fun v hv _ hx => h.shrink hs hr hv hx) endPoint end_ne
  · exact ite_eq_right h.free
  intro v i hi x
  funext d
  have eq : ((E v).game r hr).inc G x i d = ((E startPoint).game r hr).inc G x i d := by
    funext t
    simp only [Device.inc,Device.risk,game,E,replace,Function.update_of_ne hi]
  change ((E v).game r hr).score G s x i d = ((E startPoint).game r hr).score G s x i d
  rw [Device.score,Device.score,eq]
  rfl

#print axioms transfer
end Cut
end Scheme
end UE.Game.Nested
