import UniformEquilibrium.NestedChange

/-! Continuation when the member set contracts. At the left endpoint
one uses the old weighted sum. All positive parameters use the new sum.
Continuity of the best-response scores suffices across the change. -/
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
local instance {T : Type} [Fintype T] : MetricSpace (Law T) :=
  MetricSpace.induced Law.mass mass_injective inferInstance
variable [∀ s i, Nonempty (A s i)] {P : Type} [MetricSpace P]
variable {E T : P → Device I S} {k : I}

omit [∀ s i, Nonempty (A s i)] in
theorem score_eq {R U : Device I S} (G : Game A)
    (hr : R.r = U.r) (lo : R.low = U.low) (hi : R.high = U.high)
    (ray : R.ray = U.ray) (rat : R.ratio = U.ratio) : R.score G s = U.score G s := by
  have he (x : Mix A s) (i : I) : R.tilt G x i = U.tilt G x i := by
    funext j
    apply mass_injective
    funext d
    have f : R.factor G x i j = U.factor G x i j := by
      funext a
      simp only [factor,risk,hr,ray,rat]
    simp only [tilt,density,f]
  funext x i d
  have e : R.inc G x i d = U.inc G x i d := by
    funext t
    simp only [inc,risk,hr,ray,lo,hi]
  rw [score,score,he,e]

theorem number_eq {R U : Device I S} (C : Finset S) (he : R.score G s = U.score G s) :
    R.number G C s = U.number G C s := by simp only [number,Z,he]

theorem legacy {R U : Device I S} (h : R.Sound D.m η α C) (hs : s ∈ C)
    (hk : R.w k = 0)
    (same : ∀ i, i ≠ k → ∀ x : Mix A s, U.score G s x i = R.score G s x i)
    (hx : x ∈ eqSet (U.score G s)) : 0 ≤ (joint x).mean (R.F G s x) := by
  rw [identity]
  refine sum_nonneg fun i _ => ?_
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul]
  have hi : i ≠ k := fun he => hw (he.symm ▸ hk)
  obtain ⟨d,hd⟩ := (row_of_tendsto G i ((D.floors.converges D.caps) i) s).2 (R.tilt G x i)
  rw [h.tight i hw s hs] at hd
  have le := (eqSet_iff _ _).mp hx i d
  rw [same i hi] at le
  exact mul_nonneg (h.nonneg i) ((sub_nonneg.mpr hd).trans
    ((h.dominates G x i d).trans le))

theorem contract [PreconnectedSpace P] {p : P}
    (ct : Varies T) (ce : Varies E) (sub : B ⊆ C) (hs : s ∈ B)
    (eq : ∀ q, (E q).score G s = (T q).score G s)
    (old : (E p).Sound D.m η α C)
    (new : ∀ q, (T q).Sound D.m η α B)
    (ht : (E p).Tested G C s)
    (hn : ∀ q, q ≠ p → (T q).Tested G B s)
    (hz : (E p).w k = 0)
    (same : ∀ q i, i ≠ k → ∀ x : Mix A s, (E q).score G s x i = (E p).score G s x i)
    (cut : ∀ q, q ≠ p → ∀ x ∈ eqSet ((T q).score G s), G.Stays C x → G.Stays B x)
    (q : P) (hq : q ≠ p) :
    (E p).number G C s = (T q).number G B s := by
  let K (v : P) := if v = p then C else B
  have ho : K p = C := ite_eq_left rfl
  have ne (v : P) (hv : v ≠ p) : K v = B := ite_eq_right hv
  suffices tr : Tracks T G K s by
    rw [number_eq C (eq p),← ho,← ne q hq]
    exact tr.constant p q
  refine ⟨ct,?_,?_⟩
  · intro v
    by_cases hv : v = p
    · subst v
      refine Eventually.of_forall fun u x hx => ?_
      rw [ho]
      by_cases hu : u = p
      · rw [hu,ho]
      rw [ne u hu]
      exact ⟨fun h => hazard_zero (C := C) (Stays.mono (hazard_closed h.le) sub),
        fun h => hazard_zero (cut u hu x hx (hazard_closed h.le))⟩
    filter_upwards [isOpen_ne.mem_nhds hv] with u hu
    intro x _
    rw [ne u hu,ne v hv]
  intro v x hx
  by_cases hv : v = p
  · subst v
    rw [ho] at hx ⊢
    have hx' : x ∈ (E p).Z G C s := by simpa only [Z,eq] using hx
    let F (_ : P) := (E p).F G s
    have cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a) :=
      fun a => (varies_const (E p)).corner G continuous_snd a
    have off : ∀ u x a, Esc G C s a = 0 → F u x a = 0 := fun _ => old.off G
    filter_upwards [isolate ce cf off hx' ht rfl] with y hy
    intro he
    rw [← eq y.1] at he
    exact hy he (legacy old (sub hs) hz (same y.1) he)
  rw [ne v hv] at hx ⊢
  have cf : ∀ a, Continuous (fun v : P × Mix A s => (T v.1).F G s v.2 a) :=
    fun a => (ct.comp continuous_fst).corner G continuous_snd a
  have off : ∀ u x a, Esc G B s a = 0 → (T u).F G s x a = 0 := fun u => (new u).off G
  filter_upwards [isolate ct cf off hx (hn v hv) rfl] with y hy
  exact fun he => hy he ((new y.1).positive hs he)

#print axioms contract
end Device
end UE.Game.Nested
