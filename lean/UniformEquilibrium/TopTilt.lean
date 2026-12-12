import UniformEquilibrium.TopTests

/-! A fixed cutoff for tilting gives a bound on the change of any
bounded expectation. Normalization is performed separately for each
marginal. The estimate is needed even at products with vanishingly
small exit probabilities. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C : Finset S} {s : S}

theorem tilt_marginal {T : Type} [Fintype T]
    (x y : Law T) (α : T → ℝ) {L V : ℝ} (hl : 0 < L)
    (low : ∀ t, L ≤ α t) (var : x.mean (fun t => |α t - 1|) ≤ V)
    (eq : ∀ t, y.mass t * x.mean α = x.mass t * α t)
    (f : T → ℝ) (B : ℝ) (hb : 0 ≤ B) (hf : ∀ t, |f t| ≤ B) :
    |y.mean f - x.mean f| ≤ 2 * B * V / L := by
  have pos : L ≤ x.mean α := (x.const L).symm.le.trans (x.mono low)
  have change : (y.mean f - x.mean f) * x.mean α =
      x.mean (fun t => (α t - 1) * (f t - x.mean f)) := by
    have id : y.mean f * x.mean α = x.mean (fun t => α t * f t) := by
      rw [Law.mean,sum_mul]
      exact sum_congr rfl fun t _ => by rw [mul_right_comm,eq,mul_assoc]
    have point (t : T) : (α t - 1) * (f t - x.mean f) =
        α t * f t - x.mean f * α t - f t + x.mean f := by ring
    simp only [point,Law.add,Law.sub,Law.const,Law.smul]
    rw [sub_mul,id]
    ring
  have bound (t : T) :
      |(α t - 1) * (f t - x.mean f)| ≤ 2 * B * |α t - 1| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (by linarith only [hf t,x.bound hf])) (abs_nonneg _)
  have h := mean_abs_le x bound
  rw [← change,abs_mul,abs_of_pos (hl.trans_le pos),Law.smul] at h
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left pos (abs_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_left var (by positivity))))

omit [Fintype S] in
theorem tilt_product (x y : Mix A s) {V B : ℝ}
    (h : ∀ i, ∀ f : A s i → ℝ, (∀ a, |f a| ≤ B) → |(y i).mean f - (x i).mean f| ≤ V)
    (f : Joint A s → ℝ) (hf : ∀ a, |f a| ≤ B) :
    |(joint y).mean f - (joint x).mean f| ≤ Fintype.card I * V := by
  let z (H : Finset I) : Mix A s := fun i => if i ∈ H then y i else x i
  have bound (H : Finset I) :
      |(joint (z H)).mean f - (joint x).mean f| ≤ H.card * V := by
    induction H using Finset.induction_on with
    | empty =>
      have hz : z ∅ = x := by funext i; simp [z]
      simp [hz]
    | @insert j H hj ih =>
      have he (k : I) (hk : k ≠ j) : z (insert j H) k = z H k := by simp [z,hk]
      have hstep : |(joint (z (insert j H))).mean f - (joint (z H)).mean f| ≤ V := by
        rw [disintegrate j,disintegrate j (z H)]
        simp only [play_congr j he]
        rw [show z (insert j H) j = y j by simp [z],show z H j = x j by simp [z,hj]]
        exact h j _ (fun d => Law.bound _ hf)
      rw [card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add hstep ih)
  have hz : z univ = y := by funext i; simp [z]
  simpa only [hz,card_univ] using bound univ

/-- Each action with a nontrivial multiplier has conditional exit
probability at least r. The resulting constant can depend on r. -/
theorem tilt_bound (x y : Mix A s) (α : ∀ j, A s j → ℝ)
    {r L M : ℝ} (hr : 0 < r) (hl : 0 < L) (hm : 0 ≤ M)
    (low : ∀ j d, L ≤ α j d) (size : ∀ j d, |α j d - 1| ≤ M)
    (mark : ∀ j d, α j d ≠ 1 → r ≤ (play j x d).mean (Esc G C s))
    (eq : ∀ j d, (y j).mass d * (x j).mean (α j) = (x j).mass d * α j d) :
    TiltBound G C x y (Fintype.card I * (2 * (M/r) / L)) := by
  have var (j : I) : (x j).mean (fun d => |α j d - 1|) ≤ (M/r) * hazard G C x := by
    rw [hazard,transition_mean,disintegrate j,← Law.smul]
    refine Law.mono _ fun d => ?_
    by_cases h : α j d = 1
    · rw [h,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (Law.nonneg _ (esc_nonneg _))
    exact (size j d).trans (by
      have step := mul_le_mul_of_nonneg_left (mark j d h) (div_nonneg hm hr.le)
      rw [div_mul_cancel₀ _ hr.ne'] at step
      exact step)
  intro f B hb hf
  have bound (j : I) (g : A s j → ℝ) (hg : ∀ a, |g a| ≤ B) :=
    tilt_marginal (x j) (y j) (α j) hl (low j) (var j) (eq j) g B hb hg
  exact (tilt_product x y bound f hf).trans_eq (by ring)

#print axioms tilt_bound
end UE.Game.Top
