import UniformEquilibrium.IndexSaddleCompare
import UniformEquilibrium.IndexSaddleLocal

/-! Raise the outside scores, optionally adding a pull to the internal
scores of the unique varying player. At a local equilibrium the pull
costs nothing in the comparison with the protective distribution. -/
noncomputable section
namespace UE.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

def bonus (M : ∀ i, Finset (A s i)) (z : Mix A s) (p : Bool) : Score A s :=
  fun x i d => if d ∈ M i then
    (if p = true ∧ 1 < (M i).card then (z i).mass d - (x i).mass d else 0)
    else 1

def perturb (g : Score A s) (M : ∀ i, Finset (A s i)) (z : Mix A s) (p : Bool)
    (t : ℝ) : Score A s := fun x i d => g x i d + |t| * bonus M z p x i d

def cost (M : ∀ i, Finset (A s i)) (i : I) (t : ℝ) (x : Mix A s) :=
  ∑ d, (x i).mass d * (if d ∈ M i then 0 else -|t|)

variable {g : Score A s} {p : Bool} {t : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem continuous_perturb (hg : Continuous g) :
    Continuous (fun q : ℝ × Mix A s => perturb g M z p q.1 q.2) := by
  refine continuous_pi fun i => continuous_pi fun d => ?_
  have hb : Continuous (fun x => bonus M z p x i d) := by
    unfold bonus
    split
    · split
      · exact continuous_const.sub ((continuous_mass d).comp (continuous_apply i))
      exact continuous_const
    exact continuous_const
  exact ((continuous_apply d).comp ((continuous_apply i).comp (hg.comp continuous_snd))).add
    (continuous_fst.abs.mul (hb.comp continuous_snd))

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem near_best (h : x ∈ eqSet (perturb g M z p t))
    (i : I) (d : A s i) (hd : 0 < (x i).mass d) (e : A s i) :
    g x i e ≤ g x i d + 2 * |t| := by
  have bound (b : A s i) : -1 ≤ bonus M z p x i b ∧ bonus M z p x i b ≤ 1 := by
    unfold bonus
    split
    · split
      · constructor <;> linarith only [(x i).pos b,(z i).pos b,
          mass_le_one (x i) b,mass_le_one (z i) b]
      norm_num
    norm_num
  have hh := h i d hd e
  unfold perturb at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (bound d).2 (abs_nonneg t),
    mul_le_mul_of_nonneg_left (bound e).1 (abs_nonneg t)]

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem comparison (h : x ∈ eqSet (perturb g M z p t))
    (i : I) (q : Law (A s i)) (hq : p = true ∧ 1 < (M i).card → q = z i) :
    q.mean (g x i) + cost M i t x ≤ (x i).mean (g x i) := by
  have hh := (q.mono ((eqSet_iff _ _).mp h i)).trans_eq (q.const _)
  let f := perturb g M z p t x i
  have help : q.mean (g x i) + cost M i t x + (x i).mean f ≤
      (x i).mean (g x i) + q.mean f := by
    simp only [Law.mean,cost,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    dsimp only [f,perturb,bonus]
    by_cases hd : d ∈ M i
    · simp only [hd,↓reduceIte]
      split
      · next hp =>
        rw [hq hp]
        nlinarith only [mul_nonneg (abs_nonneg t)
          (sq_nonneg ((z i).mass d - (x i).mass d))]
      exact le_of_eq (by ring)
    simp only [hd,↓reduceIte]
    nlinarith only [mul_nonneg (q.pos d) (abs_nonneg t)]
  exact le_of_add_le_add_right ((help.trans (add_le_add_right hh _)))

namespace Wall
variable (W : Wall G C s M)
include W

theorem cost_lower (hx : x ∈ rectangle M) (i : I) :
    Lower (𝓝 ((0:ℝ),x)) (fun q => hazard G C q.2) (fun q => cost M i q.1 q.2) := by
  unfold cost
  refine Lower.sum (fun _ => hazard_nonneg _) _ (F := fun d (q : ℝ × Mix A s) =>
    (q.2 i).mass d * (if d ∈ M i then 0 else -|q.1|)) (fun d _ => ?_)
  by_cases hd : d ∈ M i
  · simp only [hd,↓reduceIte,mul_zero]
    exact Lower.zero (fun _ => hazard_nonneg _)
  simp only [hd,↓reduceIte]
  exact W.small continuous_snd hx hd continuous_fst.abs.neg (by simp)

theorem weighted (h : T.Sound D.m η α C) (hx : x ∈ rectangle M) (hs : s ∈ C)
    (hz : p = true → Allowed G D.m (ceiling α η) s M z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x),
      q.2 ∈ eqSet (perturb (T.score G s) M z p q.1) →
      -ε * hazard G C q.2 ≤ ∑ i, T.w i * (q.2 i).mean (T.score G s q.2 i) := by
  let score (i : I) (q : ℝ × Mix A s) := T.w i * (q.2 i).mean (T.score G s q.2 i)
  let g (q : ℝ × Mix A s) (i : I) :=
    if q.2 ∈ eqSet (perturb (T.score G s) M z p q.1) then score i q else 0
  let l := 𝓝 ((0:ℝ),x)
  let f (q : ℝ × Mix A s) := hazard G C q.2
  have pos (q) : 0 ≤ f q := hazard_nonneg _
  have hem (i) : Lower l f (fun q => g q i) := by
    by_cases hw : T.w i = 0
    · simp only [g,score,hw,zero_mul,ite_self]
      exact Lower.zero pos
    have wi := lt_of_le_of_ne (h.nonneg i) (Ne.symm hw)
    have hc := W.cost_lower hx i
    by_cases hp : p = true ∧ 1 < (M i).card
    · have hq := (W.compare_allowed h hx (hz hp.1) hs i hp.2 hw).comp
        (continuous_snd.tendsto ((0:ℝ),x))
      intro ε he
      filter_upwards [((hq.add hc).smul wi) ε he] with q hq'
      unfold g
      split
      · exact hq'.trans (mul_le_mul_of_nonneg_left
          (Saddle.comparison ‹_› i (z i) (fun _ => rfl)) wi.le)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (pos q)
    intro ε he
    filter_upwards [(hc.smul wi) ε he] with q hq
    unfold g
    split
    · next heq =>
      obtain ⟨d,hd⟩ := (D.recur s i).2 (T.tilt G q.2 i)
      have hd' : 0 ≤ T.score G s q.2 i d := by
        apply le_trans _ (h.dominates G q.2 i d)
        apply sub_nonneg.mpr
        exact (h.tight i hw s hs).ge.trans hd
      have hh := Saddle.comparison heq i (Discounted.pure d) (fun hh => (hp hh).elim)
      rw [pure_mean] at hh
      exact hq.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left hd').trans hh) wi.le)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (pos q)
  have he := Lower.sum (l := l) pos univ (F := fun i q => g q i) (fun i _ => hem i)
  intro ε hp
  filter_upwards [he ε hp] with q hq hh
  simpa only [g,hh,↓reduceIte,score,f] using hq

#print axioms weighted
end Wall
end UE.Game.Saddle
