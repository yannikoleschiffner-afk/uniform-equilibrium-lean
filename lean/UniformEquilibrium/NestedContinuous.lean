import UniformEquilibrium.NestedDevice

/-! Continuity in the labels, weights, exit indicators and positive
cutoff, including at the endpoints of both interpolation intervals. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {P : Type} [TopologicalSpace P]

theorem cont_mean {Z : Type} [Fintype Z] {p : P → Law Z} {f : P → Z → ℝ}
    (hp : Continuous p) (hf : ∀ t, Continuous fun v => f v t) :
    Continuous (fun v => (p v).mean (f v)) :=
  continuous_finsetSum _ fun t _ => ((continuous_mass t).comp hp).mul (hf t)

theorem cont_response (G : Game A) {X : P → Mix A s}
    (hx : Continuous X) (i : I) (d : A s i) :
    Continuous (fun v => G.response (X v) i d) := by
  refine continuous_induced_rng.mpr (continuous_pi fun t => ?_)
  exact (continuous_play_mean i (fun a => (G.move s a).mass t) d).comp hx

theorem cont_ramp {r e : P → ℝ} (hr : Continuous r) (he : Continuous e) (h : ∀ v, 0 < r v) :
    Continuous (fun v => ramp (r v) (e v)) :=
  continuous_const.max (continuous_const.min ((he.div hr (fun v => (h v).ne')).sub continuous_const))

theorem cont_interp {r a b : P → ℝ} (hr : Continuous r) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun v => interp (r v) (a v) (b v)) :=
  ((continuous_const.sub hr).mul ha).add (hr.mul hb)

namespace Device

structure Varies (T : P → Device I S) : Prop where
  cut : Continuous fun v => (T v).r
  low : ∀ i t, Continuous fun v => (T v).low i t
  high : ∀ i t, Continuous fun v => (T v).high i t
  ray : ∀ i t, Continuous fun v => (T v).ray i t
  ratio : ∀ i k, Continuous fun v => (T v).ratio i k
  w : ∀ i, Continuous fun v => (T v).w i

variable {T : P → Device I S} (h : Varies T)
    {Y : Type} [TopologicalSpace Y] {X : P → Mix A s}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem varies_const (T : Device I S) : Varies (fun _ : P => T) :=
  ⟨continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ => continuous_const⟩

namespace Varies
include h

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem comp {f : Y → P} (hf : Continuous f) : Varies (fun v => T (f v)) :=
  ⟨h.cut.comp hf,fun i t => (h.low i t).comp hf,fun i t => (h.high i t).comp hf,
    fun i t => (h.ray i t).comp hf,fun i k => (h.ratio i k).comp hf,fun i => (h.w i).comp hf⟩

variable (G : Game A) (hx : Continuous X)
include hx

theorem risk (i : I) (d : A s i) :
    Continuous (fun v => (T v).risk G (X v) i d) :=
  cont_mean (cont_response G hx i d) (h.ray i)

theorem inc (i : I) (d : A s i) (t : S) :
    Continuous (fun v => (T v).inc G (X v) i d t) :=
  cont_interp (cont_ramp (h.cut.div_const 2) (h.risk G hx i d) (fun v => half_pos (T v).pos))
    (h.low i t) (h.high i t)

theorem factor (i k : I) (d : A s k) :
    Continuous (fun v => (T v).factor G (X v) i k d) :=
  cont_interp (cont_ramp h.cut (h.risk G hx k d) (fun v => (T v).pos))
    continuous_const (h.ratio i k)

theorem density (i k : I) (d : A s k) :
    Continuous (fun v => (T v).density G (X v) i k d) :=
  (h.factor G hx i k d).div (cont_mean ((continuous_apply k).comp hx) (h.factor G hx i k))
    (fun v => ((T v).normal_pos G (X v) i k).ne')

theorem tilt (i : I) : Continuous (fun v => (T v).tilt G (X v) i) := by
  refine continuous_pi fun k => continuous_induced_rng.mpr (continuous_pi fun d => ?_)
  exact ((continuous_mass d).comp ((continuous_apply k).comp hx)).mul (h.density G hx i k d)

theorem score : Continuous (fun v => (T v).score G s (X v)) :=
  continuous_pi fun i => continuous_pi fun d =>
    cont_mean (cont_response G (h.tilt G hx i) i d) (h.inc G hx i d)

theorem corner (a : Joint A s) : Continuous (fun v => (T v).F G s (X v) a) := by
  refine continuous_finsetSum _ fun i _ => (h.w i).mul (Continuous.mul ?_ ?_)
  · exact continuous_finsetProd _ fun k _ => h.density G hx i k (a k)
  exact cont_mean continuous_const (h.inc G hx i (a i))

end Varies

theorem continuous_score (T : Device I S) (G : Game A) (s : S) :
    Continuous (T.score G s) := (varies_const T).score G continuous_id

#print axioms Varies.score
#print axioms Varies.corner
end Device
end UE.Game.Nested
