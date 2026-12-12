import UniformEquilibrium.BranchShared
import UniformEquilibrium.NestedBasic

/-! The directional inequality only needs the potentials to agree
near the inherited contact. This allows a contraction to remove states
from a communicating family before new labels are selected. -/
noncomputable section
namespace UE.Game
open Filter Topology Finset Correction Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem Potential.direction_common (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (same : ∀ t ∈ C, V t =ᶠ[𝓝 w] V s) (hs : s ∈ C)
    (dep : G.Departure D η C s w u ρ) :
    (∑ i, gradient (V s) w i * ρ.mean (offset w u i)) +
      c * (ρ.mean G.killed + ρ.mean (fun t => sq (u t - w))) ≤
        ρ.mean (fun t => G.live V t (u t)) - V s w := by
  let B := 2 * (G.B + 1)
  have bp : 0 < B := by unfold B; linarith [G.nonneg]
  have bd (i t) : |offset w u i t| ≤ B :=
    (abs_sub _ _).trans (by
      unfold B
      linarith only [D.box_abs lη (hu.box hη.le t) i, D.box_abs lη (hbox s hs) i])
  have all : ∀ᶠ z in 𝓝 w, ∀ t ∈ C, V t z = V s z :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht => same t ht
  obtain ⟨d,pd,agree⟩ := Metric.mem_nhds_iff.mp all
  obtain ⟨r₀, L, pr₀, pl, taylor⟩ := local_taylor (hV.smooth s) w
  let r := min r₀ (d/2)
  have pr : 0 < r := lt_min pr₀ (half_pos pd)
  refine Correction.directional (D := A s) (V := V s w) hV.positive.le pl ρ
    (fun t => G.live V t (u t)) G.killed (gradient (V s) w) (offset w u) bd ?_
  intro ε hp he
  let b := min η r / (4 * B)
  have hb : 0 < b := div_pos (lt_min hη pr) (by positivity)
  obtain ⟨x, q, δ, hd, hx⟩ := dep (min ε b) (lt_min hp hb)
  have de := hd.trans (min_le_left _ _)
  have tiny : 4 * B * δ ≤ min η r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hd.trans (min_le_right _ _))
  have small := tiny.trans (min_le_right _ _)
  let Y := V s (w + G.shiftMean C x w u)
  let S' := G.staysMean C x (fun a => V s (w + G.adjust C x w u a))
  have adj (a) (pa : 0 < (joint x).mass a) : ‖G.adjust C x w u a‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (hx.adjust_bound bp.le bd pa i).trans small
  have common (a) (hp : 0 < (joint x).mass a) (t) (ht : t ∈ C) :
      V t (w + G.adjust C x w u a) = V s (w + G.adjust C x w u a) := by
    apply agree _ t ht
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact ((adj a hp).trans (min_le_right _ _)).trans_lt (half_lt_self pd)
  have drop := hV.drop s x _ _ (hx.feasible ha hbox hη.le lη hu bp.le bd
    (tiny.trans (min_le_left _ _)))
  rw [forecast_add, hx.law.killed ha, corrected_variance, hx.law.corrected_mean ha common] at drop
  refine ⟨G.kernel C x, q, Y, S', hx.positive, hx.upper.trans de, hx.law.law,
    (hx.enlarge de he).adm, ?_, ?_,
    drop⟩
  · have hy : ‖G.shiftMean C x w u‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact (hx.shift_bound bp.le bd i).trans small
    have low := (abs_le.mp (taylor _ (hy.trans (min_le_left _ _)))).1
    change V s w + tilt (gradient (V s) w) (G.shiftMean C x w u) -
      L * sq (G.shiftMean C x w u) ≤ V s (w + G.shiftMean C x w u)
    linarith only [low]
  apply hx.law.taylor
  intro a pa
  linarith only [(abs_le.mp (taylor _ ((adj a pa).trans (min_le_left _ _)))).2]

/-- A fixed contact with its original agreement neighborhood. -/
structure SharedContact (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) : Prop where
  land : Landscape D η c V
  unsolved : ∀ t ∈ C, ¬ G.Statewise t
  box : ∀ t ∈ C, w ∈ D.box η t
  agree : ∀ s ∈ C, ∀ t ∈ C, V t =ᶠ[𝓝 w] V s

theorem Region.contact (R : Region D η c V C w) : SharedContact D η c V C w :=
  ⟨R.land,R.unsolved,R.box,fun _ hs _ ht => R.land.potential.common R.unsolved R.box
    R.land.small.1 R.land.small.2.le R.comm ht hs⟩

namespace SharedContact
variable (R : SharedContact D η c V C w)
    {α : I → ℝ} {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
include R

theorem restrict {B : Finset S} (h : B ⊆ C) : SharedContact D η c V B w :=
  ⟨R.land,fun t ht => R.unsolved t (h ht),fun t ht => R.box t (h ht),
    fun s hs t ht => R.agree s (h hs) t (h ht)⟩

theorem exit_deriv (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (neutral : ∀ i, J = {i} → ρ.mean (offset w u i) = 0) :
    fderiv ℝ (V s) w ((fun i => ρ.mean (fun t => u t i)) - w) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have hp := R.land.small.1
  have safe' : G.Admits D.m w (3*η) C x :=
    ⟨safe.1,fun i d => (safe.2 i d).trans (by linarith only [ha i,hp])⟩
  have hd := R.land.potential.direction_common R.unsolved R.box hp R.land.small.2.le hu
    (R.agree s hs) hs (ex.departure hp safe' neutral)
  have hz : 0 ≤ ρ.mean G.killed :=
    ρ.nonneg fun t => by unfold killed; split <;> norm_num
  have hv := ρ.nonneg (f := fun t => sq (u t - w)) fun t => sq_pos _
  have h := (le_add_of_nonneg_right
    (mul_nonneg R.land.potential.positive.le (add_nonneg hz hv))).trans hd
  rw [Morse.expand]
  have ho (i : I) : ρ.mean (offset w u i) = ρ.mean (fun t => u t i) - w i := by
    unfold offset
    rw [Law.sub,Law.const]
  simpa only [gradient,ho,Law.sub,Law.const,Pi.sub_apply] using h

theorem mean_bound (hu : D.Inputs η u) (ρ : Law S) (s : S) :
    (fun i => ρ.mean (fun t => u t i)) ≤ G.high s := by
  intro i
  exact (ρ.mono (f := fun t => u t i) (g := fun _ => G.B + 1)
    (fun t => ((hu.box R.land.small.1.le t) i).2)).trans_eq (ρ.const _)

#print axioms Potential.direction_common
#print axioms exit_deriv
end SharedContact
end UE.Game
