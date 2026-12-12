import UniformEquilibrium.TopRows

/-! The correction inequalities are averaged with the occupation used
to choose the rates. Their current-reward terms become negative squares. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

namespace Rows
variable (R : Rows G m c C) (r : S)

def gain (X : Table A) (i : I) (s : S) := (X s i).mean (R.g s (X s) i)

variable [∀ s i, Nonempty (A s i)]

theorem upper (hm : Converges G m) {n : ℕ} {X : Table A} {u : ℝ} (hu : 0 < u)
    (s : S) (hs : s ∈ C) (ho : R.Optimal r n X s)
    (ht : ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (i : I) (hb : ∀ t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2*u) :
    0 ≤ R.gain X i s +
      (next G X (bias G m i (rate G C r c n X i)) s - bias G m i (rate G C r c n X i) s) +
      rate G C r c n X i * (reward G X i s - c i) +
      R.K * (2*u) * hazard G C (X s) + rate G C r c n X i * u := by
  let γ := rate G C r c n X i
  have cmp := R.corrected r hm hs ho i
  have h := (abs_le.mp (ht i _ (2*u) (by positivity) ha)).2
  have eq : (joint (X s)).mean (adjustment G c m s i γ) =
      next G X (bias G m i γ) s + γ * (reward G X i s - c i) := by
    unfold adjustment next reward
    rw [transition_mean,Law.add,Law.smul,Law.sub,Law.const]
  rw [show rate G C r c n X i = γ from rfl,eq] at h
  have low := mul_le_mul_of_nonneg_left (abs_le.mp (hb s)).1 (rate_nonneg G C r c n X i)
  unfold gain
  dsimp only [γ] at h
  linarith only [cmp,h,low]

theorem averaged (hm : Converges G m) (hr : r ∈ C) {n : ℕ} {X : Table A}
    {u : ℝ} (hu : 0 < u) (ho : ∀ s ∈ C, R.Optimal r n X s)
    (ht : ∀ s ∈ C, ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (i : I) (hb : ∀ t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ s a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2*u) :
    scale n * short G C r c n X i ^ 2 ≤
      (visits G C r X n).mean (R.gain X i) +
      (2 + 2*R.K) * u * (visits G C r X n).mean (fun s => hazard G C (X s)) +
      (2 + 2*G.B) * u * scale n := by
  let π := visits G C r X n
  have h := π.mono_support (f := fun _ => 0) fun s h =>
    R.upper r hm hu s (visits_support G C r X hr n s h)
      (ho s (visits_support G C r X hr n s h))
      (ht s (visits_support G C r X hr n s h)) i hb (ha s)
  have bd := (abs_le.mp (visits_bound G C r X n _ u hb)).2
  simp only [Law.const,Law.add,Law.sub,Law.smul,π,rate_excess] at h
  have hγ : rate G C r c n X i * u ≤ scale n * (2*G.B) * u :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (short_le G C r c R.bounded n X i) (scale_pos n).le) hu.le
  linarith only [h,bd,hγ]

def L := ∑ i, R.l i

theorem aggregate (hm : Converges G m) (hr : r ∈ C) {n : ℕ} {X : Table A}
    {u : ℝ} (hu : 0 < u) (ho : ∀ s ∈ C, R.Optimal r n X s)
    (ht : ∀ s ∈ C, ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (hl : ∀ s ∈ C, ∑ i, R.l i * R.gain X i s ≤ -R.d * hazard G C (X s))
    (hb : ∀ i t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ s i a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2*u)
    (hs : R.L * (2 + 2*R.K) * u ≤ R.d) :
    ∀ i, R.l i * short G C r c n X i ^ 2 ≤ R.L * (2 + 2*G.B) * u := by
  let π := visits G C r X n
  let p := fun s => hazard G C (X s)
  let a := fun i => short G C r c n X i ^ 2
  let E := (2+2*R.K) * u * π.mean p + (2+2*G.B) * u * scale n
  have hi (i : I) : scale n * (R.l i * a i) ≤
      R.l i * π.mean (R.gain X i) + R.l i * E := by
    rw [← mul_add,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by
      dsimp only [a,E,π,p]
      exact (R.averaged r hm hr hu ho ht i (hb i) (fun s => ha s i)).trans_eq (add_assoc _ _ _))
        (R.pos i).le)
  have sum := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum,sum_add_distrib,← sum_mul] at sum
  have loss : (∑ i, R.l i * π.mean (R.gain X i)) ≤ -R.d * π.mean p := by
    simp only [← Law.smul, Law.sum]
    exact π.mono_support fun s ht => hl s (visits_support G C r X hr n s ht)
  have hp : 0 ≤ π.mean p := Law.nonneg _ fun _ => hazard_nonneg _
  have small := mul_le_mul_of_nonneg_right hs hp
  intro i
  have one : R.l i * a i ≤ ∑ j, R.l j * a j :=
    single_le_sum (f := fun j => R.l j * a j)
      (fun j _ => mul_nonneg (R.pos j).le (sq_nonneg _)) (mem_univ i)
  apply one.trans
  apply le_of_mul_le_mul_left _ (scale_pos n)
  unfold E at sum
  unfold L at small ⊢
  linarith only [sum,loss,small]

#print axioms aggregate
end Rows
end UE.Game.Top
