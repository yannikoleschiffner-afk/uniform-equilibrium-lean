import UniformEquilibrium.NestedStart

/-! Tilted product opponents. A test uses one continuous cutoff for
switching the score and a second one for changing the marginals. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

def ramp (r e : ℝ) : ℝ := max 0 (min 1 (e/r-1))

theorem ramp_mem (r e : ℝ) : ramp r e ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero {r e : ℝ} (hr : 0 < r) (he : e ≤ r) : ramp r e = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((div_le_one hr).mpr he)))

theorem ramp_one {r e : ℝ} (hr : 0 < r) (he : 2*r ≤ e) : ramp r e = 1 := by
  have t := (le_div_iff₀ hr).mpr he
  rw [ramp,min_eq_left (by linarith),max_eq_right zero_le_one]

def interp (z a b : ℝ) : ℝ := (1-z)*a + z*b

theorem interp_zero (a b : ℝ) : interp 0 a b = a := by simp [interp]
theorem interp_one (a b : ℝ) : interp 1 a b = b := by simp [interp]
theorem interp_self (z a : ℝ) : interp z a a = a := by unfold interp; ring

theorem interp_le {z a b c : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    interp z a b ≤ c := by
  calc
    _ ≤ interp z c c := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb hz.1)
    _ = _ := interp_self _ _

theorem le_interp {z a b c : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ interp z a b := by
  calc
    _ = interp z c c := (interp_self _ _).symm
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb hz.1)

theorem Law_interp {T : Type} [Fintype T] (p : Law T) (z : ℝ) (f g : T → ℝ) :
    p.mean (fun t => interp z (f t) (g t)) = interp z (p.mean f) (p.mean g) := by
  simp only [interp,Law.add,Law.smul]

structure Device (I S : Type) where
  r : ℝ
  pos : 0 < r
  low : I → S → ℝ
  high : I → S → ℝ
  ray : I → S → ℝ
  ratio : I → I → ℝ
  positive : ∀ i j, 0 < ratio i j
  diag : ∀ i, ratio i i = 1
  w : I → ℝ

namespace Device
variable (T : Device I S) (G : Game A)

def risk (x : Mix A s) (k : I) (d : A s k) := (G.response x k d).mean (T.ray k)

def inc (x : Mix A s) (i : I) (d : A s i) (t : S) :=
  interp (ramp (T.r/2) (T.risk G x i d)) (T.low i t) (T.high i t)

/-- Evaluator i perceives each action d of player k with this multiplier. -/
def factor (x : Mix A s) (i k : I) (d : A s k) :=
  interp (ramp T.r (T.risk G x k d)) 1 (T.ratio i k)

theorem factor_pos (x : Mix A s) (i k : I) (d : A s k) : 0 < T.factor G x i k d :=
  lt_of_lt_of_le (lt_min zero_lt_one (T.positive i k))
    (le_interp (ramp_mem _ _) (min_le_left _ _) (min_le_right _ _))

theorem self_factor (x : Mix A s) (i : I) (d : A s i) : T.factor G x i i d = 1 := by
  rw [factor,T.diag,interp_self]

theorem normal_pos (x : Mix A s) (i k : I) : 0 < (x k).mean (T.factor G x i k) := by
  obtain ⟨d,hd⟩ := (x k).some_mass
  exact (mul_pos hd (T.factor_pos G x i k d)).trans_le
    (single_le_sum (f := fun z => (x k).mass z * T.factor G x i k z)
      (fun z _ => mul_nonneg ((x k).pos z) (T.factor_pos G x i k z).le) (mem_univ d))

def density (x : Mix A s) (i k : I) (d : A s k) :=
  T.factor G x i k d / (x k).mean (T.factor G x i k)

def tilt (x : Mix A s) (i : I) : Mix A s := fun k => {
  mass d := (x k).mass d * T.density G x i k d
  pos d := mul_nonneg ((x k).pos d)
    (div_pos (T.factor_pos G x i k d) (T.normal_pos G x i k)).le
  total := by
    simp only [density, ← mul_div_assoc, ← sum_div]
    exact div_self (T.normal_pos G x i k).ne'
}

theorem tilt_eq (x : Mix A s) (i k : I) (d : A s k) :
    (T.tilt G x i k).mass d * (x k).mean (T.factor G x i k) =
      (x k).mass d * T.factor G x i k d := by
  simp only [tilt,density,mul_assoc,div_mul_cancel₀ _ (T.normal_pos G x i k).ne']

theorem own (x : Mix A s) (i : I) : T.tilt G x i i = x i := by
  apply mass_injective
  funext d
  have h := T.tilt_eq G x i i d
  simp only [funext (T.self_factor G x i), Law.const, mul_one] at h
  exact h

def score (s : S) : Score A s := fun x i d =>
  (G.response (T.tilt G x i) i d).mean (T.inc G x i d)

def F (s : S) (x : Mix A s) (a : Joint A s) :=
  ∑ i, T.w i * ((∏ k, T.density G x i k (a k)) * (G.move s a).mean (T.inc G x i (a i)))

theorem tilted_expect (x : Mix A s) (i : I) (f : Joint A s → ℝ) :
    (joint x).mean (fun a => (∏ k, T.density G x i k (a k)) * f a) =
      (joint (T.tilt G x i)).mean f := by
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  simp only [joint,tilt,prod_mul_distrib]

theorem score_expect (x : Mix A s) (i : I) :
    (joint (T.tilt G x i)).mean (fun a => (G.move s a).mean (T.inc G x i (a i))) =
      (x i).mean (T.score G s x i) := by
  rw [disintegrate i,T.own]
  apply Law.congr_support
  intro d _
  rw [score,response_mean]
  refine Law.congr_support _ fun a ha => ?_
  rw [(supported_play ha).1]

theorem identity (s : S) (x : Mix A s) :
    (joint x).mean (T.F G s x) = ∑ i, T.w i * (x i).mean (T.score G s x i) := by
  let f (i : I) (a : Joint A s) :=
    (∏ k, T.density G x i k (a k)) * (G.move s a).mean (T.inc G x i (a i))
  have eq : (joint x).mean (T.F G s x) = ∑ i, T.w i * (joint x).mean (f i) :=
    mean_linear (joint x) univ T.w f
  rw [eq]
  refine sum_congr rfl fun i _ => congrArg (T.w i * ·) ?_
  exact (T.tilted_expect G x i _).trans (T.score_expect G x i)

#print axioms identity
end Device
end UE.Game.Nested
