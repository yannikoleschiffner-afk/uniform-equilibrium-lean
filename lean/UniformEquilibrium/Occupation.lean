import UniformEquilibrium.Cap

/-! A public monitoring rule for repeated finite plans. The proof uses
a positive rational supermartingale instead of an exponential tail bound.
All estimates refer to the actual history-dependent profiles of Game. -/
noncomputable section
namespace UE.Game.Occupation
open Finset Filter UE.Discounted
open scoped Classical

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

/-- The public memory includes the current date within a cycle. The two
continuation potentials allow different errors at its starting states. -/
structure Plan (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (ρ : ℝ) where
  Q : Type
  valid : Q → S → Prop
  mix : Q → ∀ s, Mix A s
  step : Q → ∀ s, Joint A s → Q
  hi : Q → S → I → ℝ
  lo : Q → S → I → ℝ
  K : ℝ
  nonneg : 0 ≤ K
  upper : ∀ q s i, |hi q s i| ≤ K
  lower : ∀ q s i, |lo q s i| ≤ K
  stay : ∀ q s, valid q s → ∀ a, 0 < (joint (mix q s)).mass a →
    ∀ t, 0 < (G.move s a).mass t → valid (step q s a) t
  floor : ∀ q s, valid q s → ∀ i, m s i ≤ b i
  safe : ∀ q s, valid q s → ∀ i d,
    (play i (mix q s) d).mean (fun a => (G.move s a).mean fun t => m t i) ≤ b i + ρ
  drift_hi : ∀ q s, valid q s → ∀ i,
    (joint (mix q s)).mean (fun a => G.reward s a i +
      (G.move s a).mean (fun t => hi (step q s a) t i)) ≤ hi q s i + b i + ρ
  drift_lo : ∀ q s, valid q s → ∀ i,
    lo q s i + b i - ρ ≤ (joint (mix q s)).mean (fun a => G.reward s a i +
      (G.move s a).mean (fun t => lo (step q s a) t i))

def total (G : Game A) (s : S) (σ : Profile A) (i : I) (n : ℕ) :=
  ∑ t ∈ range n, G.stream s σ i t

theorem total_step (s : S) (σ : Profile A) (i : I) (n : ℕ) :
    total G s σ i (n+1) = (productLaw σ [] s).mean fun a =>
      G.reward s a i + (G.move s a).mean (fun t => total G t (after σ s a) i n) := by
  simp only [total, sum_range_succ', stream_succ, Law.sum, Law.add]
  rw [add_comm]
  rfl

theorem total_bound (s : S) (σ : Profile A) (i : I) (n : ℕ) :
    |total G s σ i n| ≤ n * G.B := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range n) (fun t _ => G.stream_bound s σ i t)

structure Punish (G : Game A) (m : S → I → ℝ) (ρ : ℝ) where
  σ : I → Profile A
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ s i τ, Deviation (σ i) τ i → ∀ n,
    total G s τ i n ≤ n * (m s i + ρ) + C

theorem punish_exists (hcap : G.Cap m) (hρ : 0 < ρ) : Nonempty (Punish G m ρ) := by
  choose σ hσ using fun i s => hcap s i ρ hρ
  have large : ∀ᶠ n : ℕ in atTop, ∀ i s τ, Deviation (σ i s) τ i →
      avg (G.stream s τ i) n ≤ m s i + ρ :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => hσ i s
  obtain ⟨N, hN⟩ := eventually_atTop.1 large
  let R := ∑ s, ∑ i, |m s i|
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hB := G.nonneg
  refine ⟨fun i => glue (σ i), N * (G.B + R), by positivity, ?_⟩
  intro s i τ hd n
  rcases le_total N n with h | h
  · obtain ⟨ν, hν, eq⟩ := G.continuation_dev (σ i) hd s
    have le := hN n h i s ν hν
    have hn : 0 ≤ (n : ℝ) := by positivity
    have eq' : total G s τ i n = n * avg (G.stream s ν i) n := by
      rw [total,eq,avg]
      by_cases hz : n = 0
      · simp [hz]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (n : ℝ) ≠ 0)]
    rw [eq']
    exact (mul_le_mul_of_nonneg_left le hn).trans (le_add_of_nonneg_right (by positivity))
  · have hm : |m s i| ≤ R :=
      (single_le_sum (f := fun j => |m s j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
        (single_le_sum (f := fun t => ∑ j, |m t j|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))
    have step := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (add_nonneg hB hR)
    have hmn := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 (Nat.cast_nonneg (α := ℝ) n)
    have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hρ.le
    linarith only [step, hmn, hr, (abs_le.mp (total_bound (G := G) s τ i n)).2]

/-- With budget w, an action of score x leaves w + ρ - x. The test stops
at negative budgets. At nonnegative budgets this barrier has nonpositive
conditional drift for a player who follows the prescription. -/
def risk (D w : ℝ) : ℝ := D / (D + w)

structure Barrier (ρ L : ℝ) where
  D : ℝ
  pos : L < D
  large : L^2 + ρ * L ≤ ρ * D

theorem barrier_exists {L : ℝ} (hρ : 0 < ρ) (_hL : 0 ≤ L) :
    Nonempty (Barrier ρ L) := by
  refine ⟨L + 1 + L^2 / ρ, by linarith [div_nonneg (sq_nonneg L) hρ.le], ?_⟩
  have := mul_div_cancel₀ (L^2) hρ.ne'
  linarith

namespace Barrier
variable {L : ℝ} (Z : Barrier ρ L)

theorem risk_step (hρ : 0 < ρ) (hL : 0 ≤ L) {w x : ℝ} (hw : 0 ≤ w) (hx : |x| ≤ L) :
    risk Z.D (w + ρ - x) ≤ risk Z.D w + (Z.D / (Z.D + w)^2) * x := by
  have hD := Z.pos
  have hpos : 0 < Z.D := hL.trans_lt hD
  have p : 0 < Z.D + (w + ρ - x) := by linarith [(abs_le.mp hx).2]
  have q : 0 < Z.D + w := by positivity
  have hsq : x^2 ≤ L^2 := sq_le_sq.mpr (hx.trans (le_abs_self L))
  have h : 0 ≤ ρ * (Z.D + w) + ρ * x - x^2 := by
    linarith only [hsq, Z.large, mul_nonneg hρ.le hw,
      mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hρ.le]
  unfold risk
  field_simp
  nlinarith only [h, mul_nonneg hpos.le h]

theorem risk_nonneg (hL : 0 ≤ L) {w : ℝ} (hw : -L ≤ w) : 0 ≤ risk Z.D w :=
  div_nonneg (hL.trans Z.pos.le) (by linarith [Z.pos])

theorem risk_cross (_hL : 0 ≤ L) {w : ℝ} (hw : -L ≤ w) (h' : w < 0) : 1 ≤ risk Z.D w := by
  rw [risk, le_div_iff₀ (by linarith [Z.pos] : 0 < Z.D + w)]
  linarith

end Barrier

variable {s : S}

omit [Fintype S] in
theorem action_of_pos {x : Mix A s} {a : Joint A s}
    (h : 0 < (joint x).mass a) (i : I) : 0 < (x i).mass (a i) := by
  rcases ((x i).pos (a i)).eq_or_lt with hz | hp
  · have eq : (joint x).mass a = 0 := prod_eq_zero (mem_univ i) hz.symm
    exact (h.ne' eq).elim
  exact hp

omit [Fintype S] in
theorem play_pos {x : Mix A s} {a : Joint A s} {i : I} {d : A s i}
    (h : 0 < (play i x d).mass a) :
    a i = d ∧ ∀ j, j ≠ i → 0 < (x j).mass (a j) := by
  have h' := action_of_pos h i
  rw [Function.update_self] at h'
  constructor
  · by_contra hn
    simp [Discounted.pure,hn] at h'
  intro j hj
  simpa only [Function.update_of_ne hj] using action_of_pos h j

omit [Fintype S] in
theorem marginal (x : Mix A s) (i : I) (f : A s i → ℝ) :
    (joint x).mean (fun a => f (a i)) = (x i).mean f := by
  rw [disintegrate i]
  refine Law.congr_support _ fun d _ => ?_
  exact (Law.congr_support _ fun a ha =>
    congrArg f (play_pos ha).1).trans ((play i x d).const (f d))

namespace Plan
variable (P : Plan G m b ρ)

def outcome (q : P.Q) (s : S) (i : I) (a : Joint A s) : ℝ :=
  G.reward s a i + (G.move s a).mean (fun t => P.hi (P.step q s a) t i)

def score (q : P.Q) (s : S) (i : I) (d : A s i) : ℝ :=
  (play i (P.mix q s) d).mean (P.outcome q s i) -
  (joint (P.mix q s)).mean (P.outcome q s i)

def L : ℝ := 2 * (G.B + P.K)

theorem L_nonneg : 0 ≤ P.L := by
  unfold L
  have := G.nonneg
  have := P.nonneg
  positivity

theorem score_bound (q : P.Q) (s : S) (i : I) (d : A s i) :
    |P.score q s i d| ≤ P.L := by
  have hb (a : Joint A s) : |P.outcome q s i a| ≤ G.B + P.K :=
    (abs_add_le _ _).trans (add_le_add (G.bounded s a i)
      (Law.bound _ fun t => P.upper _ t i))
  refine (abs_sub _ _).trans ?_
  rw [L, two_mul]
  exact add_le_add (Law.bound _ hb) (Law.bound _ hb)

theorem score_mean (q : P.Q) (s : S) (i : I) :
    (P.mix q s i).mean (P.score q s i) = 0 := by
  unfold score
  rw [Law.sub, Law.const]
  rw [← disintegrate, sub_self]

def advance (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) (i : I) : ℝ :=
  w i + ρ - P.score q s i (a i)

theorem advance_lower (hρ : 0 < ρ) (q : P.Q) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : S) (a : Joint A s) (i : I) : -P.L ≤ P.advance q w s a i := by
  unfold advance
  linarith [(abs_le.mp (P.score_bound q s i (a i))).2, hw i]

def exposure (Z : Barrier ρ P.L) (J : Finset I) (w : I → ℝ) :=
  ∑ j ∈ J, risk Z.D (w j)

theorem exposure_mean (Z : Barrier ρ P.L) (hρ : 0 < ρ) (q : P.Q)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : S) (J : Finset I) (x : Mix A s)
    (hx : ∀ j ∈ J, x j = P.mix q s j) :
    (joint x).mean (fun a => P.exposure Z J (P.advance q w s a)) ≤ P.exposure Z J w := by
  unfold exposure
  rw [← Law.sum]
  refine sum_le_sum fun j hj => ?_
  unfold advance
  rw [marginal x j (fun d => risk Z.D (w j + ρ - P.score q s j d)), hx j hj]
  refine (Law.mono _ (fun d => Z.risk_step hρ P.L_nonneg (hw j) (P.score_bound q s j d))).trans ?_
  rw [Law.add, Law.const, Law.smul, score_mean, mul_zero, add_zero]

def cost (Z : Barrier ρ P.L) (J : Finset I) (w : I → ℝ) :=
  2 * G.B * P.exposure Z J w

theorem cost_nonneg (Z : Barrier ρ P.L) (J : Finset I) {w : I → ℝ}
    (hw : ∀ i, -P.L ≤ w i) : 0 ≤ P.cost Z J w :=
  mul_nonneg (mul_nonneg (by norm_num) G.nonneg)
    (sum_nonneg fun j _ => Z.risk_nonneg P.L_nonneg (hw j))

theorem cost_cross (Z : Barrier ρ P.L) (J : Finset I) {w : I → ℝ}
    (hw : ∀ i, -P.L ≤ w i) {j : I} (hj : j ∈ J) (hc : w j < 0) :
    2 * G.B ≤ P.cost Z J w := by
  apply le_mul_of_one_le_right (mul_nonneg (by norm_num) G.nonneg)
  exact (Z.risk_cross P.L_nonneg (hw j) hc).trans
    (single_le_sum (f := fun i => risk Z.D (w i))
      (fun i _ => Z.risk_nonneg P.L_nonneg (hw i)) hj)

theorem cost_mean (Z : Barrier ρ P.L) (hρ : 0 < ρ) (q : P.Q)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : S) (J : Finset I) (x : Mix A s)
    (hx : ∀ j ∈ J, x j = P.mix q s j) :
    (joint x).mean (fun a => P.cost Z J (P.advance q w s a)) ≤ P.cost Z J w := by
  unfold cost
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left (P.exposure_mean Z hρ q hw s J x hx)
    (mul_nonneg (by norm_num) G.nonneg)

/-- Test support before examining the scores. -/
def alarm (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) : Option I :=
  if h : ∃ i, (P.mix q s i).mass (a i) = 0 then some h.choose
  else if h : ∃ i, P.advance q w s a i < 0 then some h.choose
  else none

theorem alarm_off (q : P.Q) (w : I → ℝ) (s : S) (i : I) (d : A s i)
    (hd : (P.mix q s i).mass d = 0)
    (a : Joint A s) (ha : 0 < (play i (P.mix q s) d).mass a) :
    P.alarm q w s a = some i := by
  obtain ⟨eq,h⟩ := play_pos ha
  have hoff : ∃ j, (P.mix q s j).mass (a j) = 0 := ⟨i, eq ▸ hd⟩
  rw [alarm,dite_eq_left hoff]
  exact congrArg some (by
    by_contra hn
    exact (h _ hn).ne' hoff.choose_spec)

theorem alarm_on (q : P.Q) (w : I → ℝ) (s : S)
    (a : Joint A s) (ha : 0 < (joint (P.mix q s)).mass a) :
    (P.alarm q w s a = none ∧ ∀ j, 0 ≤ P.advance q w s a j) ∨
    (∃ j, P.alarm q w s a = some j ∧ P.advance q w s a j < 0) := by
  have hs : ¬∃ j, (P.mix q s j).mass (a j) = 0 := by
    rintro ⟨j,hj⟩
    exact (action_of_pos ha j).ne' hj
  rw [alarm, dite_eq_right hs]
  split
  · next h => exact Or.inr ⟨_,rfl,h.choose_spec⟩
  next h => exact Or.inl ⟨rfl, fun j => le_of_not_gt fun hj => h ⟨j,hj⟩⟩

theorem supported (q : P.Q) (s : S) (i : I) (d : A s i)
    (hd : 0 < (P.mix q s i).mass d)
    (a : Joint A s) (ha : 0 < (play i (P.mix q s) d).mass a) :
    0 < (joint (P.mix q s)).mass a := by
  obtain ⟨eq,h⟩ := play_pos ha
  apply prod_pos
  intro j _
  by_cases hj : j = i
  · subst j
    rw [eq]
    exact hd
  exact h _ hj

variable (U : Punish G m ρ)

/-- Read the completed stages chronologically. At an alarm, pass only
the subsequent history to the punishment strategy. -/
def read : P.Q → (I → ℝ) → History A → ∀ t, Mix A t
  | q, _, [] => P.mix q
  | q, w, ⟨s,a⟩ :: h =>
    match P.alarm q w s a with
    | none => read (P.step q s a) (P.advance q w s a) h
    | some j => fun t i => U.σ j i h.reverse t

def policy (q : P.Q) (w : I → ℝ) : Profile A :=
  fun i h s => P.read U q w h.reverse s i

theorem policy_first (q : P.Q) (w : I → ℝ) (s : S) :
    productLaw (P.policy U q w) [] s = joint (P.mix q s) := rfl

theorem policy_continue (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s)
    (h : P.alarm q w s a = none) :
    after (P.policy U q w) s a = P.policy U (P.step q s a) (P.advance q w s a) := by
  funext i l t
  simp [after, policy, read, h]

theorem policy_stop (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) (j : I)
    (h : P.alarm q w s a = some j) :
    after (P.policy U q w) s a = U.σ j := by
  funext i l t
  simp [after, policy, read, h]

#print axioms cost_mean
#print axioms policy_stop
end Plan
end UE.Game.Occupation
