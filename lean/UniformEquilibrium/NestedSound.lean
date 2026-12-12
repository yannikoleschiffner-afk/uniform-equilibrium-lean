import UniformEquilibrium.NestedContinuous

/-! At zero hazard only actions outside the support can carry a
nontrivial multiplier. Incentive comparisons reduce to the original
product even for actions that are never played. -/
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
variable {m : S → I → ℝ} {T : Device I S}

def Z (T : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  eqSet (T.score G s) ∩ {x | hazard G C x = 0}

def Loss (T : Device I S) (G : Game A) (C : Finset S) (s : S) : Prop :=
  ∃ b ξ : ℝ, 0 < b ∧ 0 < ξ ∧ ∀ x ∈ T.Z G C s, ∀ᶠ y in 𝓝 x,
    (∀ i d, 0 < (y i).mass d → ∀ e, T.score G s y i e ≤ T.score G s y i d + ξ) →
      (∑ i, T.w i * (y i).mean (T.score G s y i)) ≤ -b * hazard G C y

structure Sound (T : Device I S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) : Prop where
  nonneg : ∀ i, 0 ≤ T.w i
  tight : ∀ i, T.w i ≠ 0 → ∀ t ∈ C, m t i = α i + η
  vanish : ∀ i, ∀ t ∈ C, T.low i t = 0 ∧ T.high i t = 0 ∧ T.ray i t = 0
  ray : ∀ i t, T.ray i t ≤ outside C t
  floor : ∀ i t, m t i - (α i + η) ≤ T.low i t ∧ m t i - (α i + η) ≤ T.high i t

namespace Sound
variable (h : T.Sound m η α C)
include h

theorem on_support (hx : G.Stays C x) (k : I) (d : A s k) (hd : 0 < (x k).mass d) :
    T.risk G x k d ≤ 0 :=
  ((G.response x k d).mono (h.ray k)).trans_eq (chance_zero hx _ _ hd)

theorem normal (hx : G.Stays C x) (i k : I) : (x k).mean (T.factor G x i k) = 1 := by
  refine (Law.congr_support _ (g := fun _ => 1) ?_).trans (Law.const _ 1)
  intro d hd
  rw [factor,ramp_zero T.pos ((h.on_support hx k d hd).trans T.pos.le),interp_zero]

theorem untilted (hx : G.Stays C x) (i : I) : T.tilt G x i = x := by
  funext k
  apply mass_injective
  funext d
  have he := T.tilt_eq G x i k d
  rw [h.normal hx,mul_one] at he
  rw [he]
  rcases ((x k).pos d).eq_or_lt with hz | hp
  · rw [← hz,zero_mul]
  rw [factor,ramp_zero T.pos ((h.on_support hx k d hp).trans T.pos.le),interp_zero,mul_one]

theorem dominates (G : Game A) (x : Mix A s) (i : I) (d : A s i) :
    G.ordinary s m (T.tilt G x i) i d - (α i + η) ≤ T.score G s x i d := by
  rw [ordinary, ← response_mean,score]
  have low (t : S) : m t i - (α i + η) ≤ T.inc G x i d t :=
    le_interp (ramp_mem _ _) (h.floor i t).1 (h.floor i t).2
  simpa only [Law.sub,Law.const] using (G.response (T.tilt G x i) i d).mono low

theorem inc_zero (G : Game A) (x : Mix A s) (i : I) (d : A s i) (t : S) (ht : t ∈ C) :
    T.inc G x i d t = 0 := by
  rw [inc,(h.vanish i t ht).1,(h.vanish i t ht).2.1,interp_self]

theorem zero {i : I} {d : A s i} (hx : G.Stays C x)
    (hi : G.Stays C (Function.update x i (Discounted.pure d))) : T.score G s x i d = 0 := by
  rw [score,h.untilted hx]
  exact zero_off (h.inc_zero G x i d) hi

theorem supported_zero (hx : G.Stays C x) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    T.score G s x i d = 0 :=
  h.zero hx (hazard_closed (chance_zero hx _ _ hd).le)

theorem nonpos (hx : x ∈ T.Z G C s) (i : I) (d : A s i) : T.score G s x i d ≤ 0 := by
  obtain ⟨e,he⟩ := (x i).some_mass
  exact (hx.1 i e he d).trans_eq (h.supported_zero (hazard_closed hx.2.le) i e he)

theorem safe (hx : x ∈ T.Z G C s) : G.Admits m α η C x := by
  have st : G.Stays C x := hazard_closed hx.2.le
  refine ⟨st,fun i d => ?_⟩
  have hb := (h.dominates G x i d).trans (h.nonpos hx i d)
  rw [h.untilted st] at hb
  exact sub_nonpos.mp hb

theorem indifferent (hx : x ∈ T.Z G C s) {i : I} {d : A s i}
    (best : ∀ e, T.score G s x i e ≤ T.score G s x i d) :
    (G.response x i d).mean (T.inc G x i d) = 0 := by
  have st := (h.safe hx).1
  obtain ⟨e,he⟩ := (x i).some_mass
  have hz := le_antisymm (h.nonpos hx i d) ((h.supported_zero st i e he).symm.le.trans (best e))
  rwa [score,h.untilted st] at hz

theorem off (G : Game A) (x : Mix A s) (a : Joint A s) (ha : Esc G C s a = 0) :
    T.F G s x a = 0 := by
  apply sum_eq_zero
  intro i _
  rw [inactive _ (h.inc_zero G x i (a i)) _ ha,mul_zero,mul_zero]

end Sound
#print axioms Sound.safe
end Device
end UE.Game.Nested
