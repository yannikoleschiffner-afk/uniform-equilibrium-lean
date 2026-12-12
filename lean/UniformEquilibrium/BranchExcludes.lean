import UniformEquilibrium.Branch
import UniformEquilibrium.IndexRectangle
import UniformEquilibrium.SafeActions

/-! A controller mixing two top actions must separate the strict
sublevel at each deterministic target. The assigned continuation depends
on the public action, allowing both actions to have the same target. -/
noncomputable section
namespace UE.Game.Block
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e z : I → ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
    {M : ∀ i, Finset (A s i)} {a : Joint A s} {k : I} {d : A s k}
variable (B : Block D η c V H C b w u)
include B

private theorem gradient_gap (hs : s ∈ C) (ht : t ∈ C)
    (hz : z ∈ Morse.below (V t) (D.lo η t) (G.high t) b) :
    ∀ᶠ n : ℕ in atTop, let q := 1/((n:ℝ)+1)
      (∀ i, w i - η < (w + q • (z-w)) i) ∧
      b + q * (V t z - b) < V s (w + q • (z-w)) := by
  let f (r : ℝ) := w + r • (z-w)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = w := by simp [f]
  have hf : Morse.Feasible (D.lo η s) (G.high s) w (z-w) := by
    intro i
    exact ⟨fun h => sub_nonneg.mpr (le_trans (B.shared_floor hs i h t ht).le (hz.1.1 i)),
      fun h => sub_nonpos.mpr (le_trans (hz.1.2 i) h.ge)⟩
  have h₀ : V t z - b < fderiv ℝ (V s) w (z-w) :=
    (sub_neg.mpr hz.2).trans_le (B.stat s (B.sub hs) _ hf)
  have hg := B.land.potential.smooth s
  have hd : Continuous (fun r => fderiv ℝ (V s) (f r) (z-w)) :=
    ((Morse.gradient_smooth hg).continuous.comp hc).clm_apply continuous_const
  have hm : ∀ᶠ r in 𝓝 (0:ℝ), V t z - b < fderiv ℝ (V s) (f r) (z-w) :=
    (hd.tendsto 0).eventually (eventually_gt_nhds (by simpa only [he]))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hm
  have hy : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, w i - η < f r i := by
    refine eventually_all.mpr fun i => ?_
    have h : w i - η < f 0 i := by rw [he]; exact sub_lt_self _ B.land.small.1
    exact (((continuous_apply i).comp hc).tendsto 0).eventually (eventually_gt_nhds h)
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hq.eventually (eventually_lt_nhds hε),hq.eventually hy] with n hn hn'
  refine ⟨hn',?_⟩
  have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
  obtain ⟨r, hr, hmean⟩ := Morse.line_mean (hg.differentiable (by simp)) w (z-w) hp
  have hb : r ∈ Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball, abs_of_pos hr.1] using hr.2.trans hn
  have hgrad : V t z - b < fderiv ℝ (V s) (w + r • (z-w)) (z-w) := hball hb
  rw [hmean,B.level s (B.sub hs),lt_div_iff₀ hp] at hgrad
  linarith only [hgrad]

omit B [Fintype S] in
private theorem pair_mean (a : Joint A s) (k : I) (d : A s k) (n : ℕ)
    (f : Joint A s → ℝ) :
    (joint (tremble (fun j => Discounted.pure (Function.update a k d j)) a {k} n)).mean f =
      f (Function.update a k d) + 1/((n:ℝ)+1) * (f a - f (Function.update a k d)) := by
  let x (v : Joint A s) := fun j => Discounted.pure (v j)
  have hj (v : Joint A s) : (joint (A := A) (s := s) (x v)).mean f = f v := by
    have hu : (joint (A := A) (s := s) (x v)).mass v = 1 := by simp [joint,x,Discounted.pure]
    rw [law_one hu,pure_mean]
  have he (y : Mix A s) : tremble y a ∅ n = y := by funext j; simp [tremble]
  have hf : force (x (Function.update a k d)) a {k} = x a := by
    funext j
    by_cases h : j = k
    · subst j
      simp [force,x]
    simp [force,x,h]
  have hm := tremble_split (x (Function.update a k d)) a ∅ n k (notMem_empty _) f
  rw [he,he,hf,hj,hj] at hm
  refine hm.trans ?_
  field_simp
  ring

theorem excludes (hs : s ∈ C)
    (hM : ∀ x ∈ rectangle M, G.Stays C x ∧ x ∈ eqSet (G.ordinary s u))
    (ha : ∀ i, a i ∈ M i) (hd : d ∈ M k) (hne : d ≠ a k)
    (ht : t ∈ C) (htarget : (G.move s a).mass t = 1) :
    ∀ z ∈ Morse.below (V t) (D.lo η t) (G.high t) b, z k ≠ w k := by
  intro z hz hzk
  obtain ⟨n,hnear,hgap⟩ := (B.gradient_gap hs ht hz).exists
  let q := 1/((n:ℝ)+1)
  let a' := Function.update a k d
  let y : Mix A s := fun j => Discounted.pure (a' j)
  let x := tremble y a {k} n
  let W := fun (v : Joint A s) (r : S) => if v = a ∧ r = t then z else u r
  let Y := w + q • (z-w)
  have he : a' ≠ a := by
    intro eq
    exact hne ((Function.update_self k d a).symm.trans (congrFun eq k))
  have hy : y ∈ rectangle M := by
    intro i d' hp
    have e : d' = a' i := by
      by_contra hn
      simp [y,Discounted.pure,hn] at hp
    rw [e]
    by_cases h : i = k
    · subst i
      simpa [a'] using hd
    simpa [a',h] using ha i
  have hx : x ∈ rectangle M := by
    intro i d' hp
    rcases tremble_support y a {k} n i d' hp with h | ⟨_,rfl⟩
    · exact hy i d' h
    exact ha i
  have hc (r : S) (hr : 0 < (G.move s a').mass r) : r ∈ H :=
    B.sub ((hM y hy).1 r (reachable (x := y)
      (by simp [y,joint,Discounted.pure]) hr))
  have hu (f : S → (I → ℝ) → ℝ) {v : ℝ} (hf : ∀ r ∈ H, f r w = v) :
      G.forecast x (fun p r => f r (W p r)) = v + q * (f t z - v) := by
    have hv : (G.move s a').mean (fun r => f r (W a' r)) = v := by
      refine (Law.congr_support _ ?_).trans (Law.const _ _)
      intro r hr
      simp only [W,he,false_and,↓reduceIte,B.fixed r (hc r hr),hf r (hc r hr)]
    rw [forecast,pair_mean,law_one htarget,pure_mean,hv]
    simp [W,q]
  have hstay := (hM x hx).1.mono B.sub
  have htie := (hM x hx).2
  have hzbox : z ∈ D.box η t := by rw [Data.box_eq]; exact hz.1
  have feasible : G.Feasible D.m η x W Y := by
    constructor
    · intro v _ r
      unfold W
      split
      · next h =>
          rw [h.2]
          exact ⟨fun h => (B.unsolved t (B.sub ht) h).elim, fun _ i =>
            ⟨by linarith only [(hzbox i).1,B.land.small.1],
              by linarith only [D.box_abs B.land.small.2.le hzbox i]⟩⟩
      exact B.inputs.label B.land.small.1.le B.land.small.2.le r
    · intro i d' hp
      by_cases hi : i = k
      · subst i
        have hW (v : Joint A s) (r : S) : W v r k = u r k := by
          unfold W
          split
          · next h => rw [h.2,hzk,B.fixed t (B.sub ht)]
          rfl
        simp only [hW,Y,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,hzk,sub_self,smul_zero,add_zero]
        exact hstay.on_path B.fixed k d' hp
      have hd' : d' = a' i := by
        by_contra hn
        simp [x,tremble,hi,y,Discounted.pure,hn] at hp
      have hm : play i x d' = joint x := by
        have hi' : Discounted.pure d' = x i := by simp [x,tremble,hi,y,hd']
        rw [play,hi',Function.update_eq_self]
      rw [hm]
      exact hu (fun _ z => z i) (fun _ _ => rfl)
    intro i d' _
    exact ((B.toPending.top_safe htie hstay).2 i d').trans (by
      change w i + η ≤ (w + q • (z-w)) i + 6*η
      linarith only [hnear i,B.land.small.1])
  have drop := B.land.potential.drop _ _ _ _ feasible
  have pp : 0 ≤ G.forecast x (fun v r => G.killed r + sq (W v r - Y)) :=
    Law.nonneg _ fun v => Law.nonneg _ fun r =>
      add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)
  have hv := hu (G.live V) (v := b) (fun r hr => by
    simp [live,B.unsolved r hr,B.level r hr])
  rw [show G.live V t z = V t z by simp [live,B.unsolved t (B.sub ht)]] at hv
  exact hgap.not_ge ((le_add_of_nonneg_right
    (mul_nonneg B.land.potential.positive.le pp)).trans (drop.trans_eq hv))

#print axioms excludes
end UE.Game.Block
