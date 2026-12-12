import UniformEquilibrium.MinimalExit
import UniformEquilibrium.MorseStationary

/-!
At a saddle, any payoff change along a direction of negative curvature
that preserves the supported incentive equations must vanish at every
public outcome of positive probability.
-/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}

structure Region (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) : Prop where
  land : Landscape D η c V
  unsolved : ∀ t ∈ C, ¬ G.Statewise t
  box : ∀ t ∈ C, w ∈ D.box η t
  comm : G.Communicates D.m w (3*η) C

structure Down (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (s : S) (w e : I → ℝ) : Prop where
  stat : Morse.Stationary (V s) (D.lo η s) (G.high s) w
  tangent : Morse.Tangent (D.lo η s) (G.high s) w e
  negative : Morse.Bend (V s) w e < 0

theorem Region.line (R : Region D η c V C w) (hs : s ∈ C) (h : Down D η V s w e) :
    ∀ᶠ z : ℝ in 𝓝 0, z ≠ 0 → V s (w + z • e) < V s w := by
  have sm := R.land.potential.smooth s
  have hw := R.box s hs
  rw [Data.box_eq] at hw
  obtain ⟨U, W, hU, hW, _, _, rays, _, _⟩ :=
    Morse.negative_branches sm hw h.tangent.feasible h.tangent.neg.feasible h.stat h.negative
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have side := eventually_nhdsWithin_iff.mp rays
  filter_upwards [side, hn.eventually side] with z hp hn' ne
  rcases ne.lt_or_gt with hl | hh
  · have hm := (Morse.part_subset hW (hn' (neg_pos.mpr hl)).2).2
    simpa only [neg_smul, sub_neg_eq_add, Set.mem_ofPred] using hm
  exact (Morse.part_subset hU (hp hh).1).2

theorem Region.label (R : Region D η c V C w) (t : S) (ht : t ∈ C)
    {z : I → ℝ} (hz : ‖z‖ ≤ η) : G.Label D.m η t (w + z) := by
  refine ⟨fun hs => (R.unsolved t ht hs).elim, fun _ i => ?_⟩
  have hb : |z i| ≤ η := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z i).trans hz
  have lw := (R.box t ht i).1
  have bw := D.box_abs R.land.small.2.le (R.box t ht) i
  rw [Pi.add_apply]
  exact ⟨by linarith only [lw, R.land.small.1, (abs_le.mp hb).1],
    (abs_add_le _ _).trans (by linarith only [bw, hb, R.land.small.2])⟩

theorem Region.freeze (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3*η) C x) (h : Down D η V s w e)
    (Z : Joint A s → S → ℝ)
    (center : ∀ i d, 0 < (x i).mass d → e i ≠ 0 →
      (play i x d).mean (fun a => (G.move s a).mean (Z a)) = 0)
    (a : Joint A s) (pa : 0 < (joint x).mass a) (t : S) (pt : 0 < (G.move s a).mass t) :
    Z a t = 0 := by
  have Vp := R.land.potential
  have ηp := R.land.small.1
  have ηl := R.land.small.2.le
  have tiny : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b v,
      ‖(r * Z b v) • e‖ ≤ η ∧
        (r * Z b v ≠ 0 → V s (w + (r * Z b v) • e) < V s w) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun v => ?_
    have lim : Tendsto (fun r : ℝ => r * Z b v) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).mul_const (Z b v)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have cont : Tendsto (fun r => ‖(r * Z b v) • e‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (lim.smul_const e).norm
    exact (cont.eventually (ge_mem_nhds ηp)).and (lim.eventually (R.line hs h))
  obtain ⟨r, hr, small⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and tiny).exists
  let W := fun b v => if v ∈ C then w + (r * Z b v) • e else
    if G.Statewise v then D.v v else D.m v
  have feasible : G.Feasible D.m η x W w := by
    refine ⟨?_, ?_, fun i d _ => (hx.2 i d).trans (by linarith only [ηp])⟩
    · intro b _ v
      by_cases hv : v ∈ C
      · simpa only [W, hv, ↓reduceIte] using R.label v hv (small b v).1
      constructor
      · intro solved
        simp only [W, hv, solved, ↓reduceIte]
        exact D.solved v solved
      intro active i
      simp only [W, hv, active, ↓reduceIte]
      exact ⟨by linarith, by linarith [D.bound v i]⟩
    intro i d hd
    rw [Law.congr_support _ (g := fun b => (G.move s b).mean
      (fun v => w i + (r * e i) * Z b v)) ?_]
    · simp only [Law.add, Law.const, Law.smul]
      by_cases zero : e i = 0
      · simp [zero]
      rw [center i d hd zero, mul_zero, add_zero]
    intro b pb
    refine Law.congr_support _ fun v pv => ?_
    have hv := hx.1 v (reachable ((supported_play pb).2.mpr hd) pv)
    simp only [W, hv, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have drop := Vp.drop s x W w feasible
  have pp : 0 ≤ G.forecast x (fun b v => G.killed v + sq (W b v - w)) :=
    Law.nonneg _ fun b => Law.nonneg _ fun v =>
      add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)
  let f := fun b v => G.live V v (W b v)
  have bd : V s w ≤ G.forecast x f :=
    (le_add_of_nonneg_right (mul_nonneg Vp.positive.le pp)).trans drop
  have out (b) (pb : 0 < (joint x).mass b) (v) (pv : 0 < (G.move s b).mass v) :
      f b v = V s (w + (r * Z b v) • e) := by
    have hv := hx.1 v (reachable pb pv)
    simp only [f, live, R.unsolved v hv, W, hv, ↓reduceIte]
    apply Vp.common_at R.unsolved R.box ηp.le ηl _ R.comm hv hs
    intro i
    rw [← Real.dist_eq]
    apply (dist_le_pi_dist _ _ i).trans
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (small b v).1
  have le (b) (pb : 0 < (joint x).mass b) (v) (pv : 0 < (G.move s b).mass v) :
      f b v ≤ V s w := by
    rw [out b pb v pv]
    by_cases zero : r * Z b v = 0
    · simp [zero]
    exact ((small b v).2 zero).le
  have he := (joint x).at_ceiling (f := fun b => (G.move s b).mean (f b)) bd
    (fun b pb => ((G.move s b).mono_support (le b pb)).trans_eq ((G.move s b).const _)) a pa
  have equal := (G.move s a).at_ceiling he.ge (le a pa) t pt
  rw [out a pa t pt] at equal
  by_contra hn
  exact ((small a t).2 (mul_ne_zero hr.ne' hn)).ne equal

#print axioms Region.freeze
end UE.Game
