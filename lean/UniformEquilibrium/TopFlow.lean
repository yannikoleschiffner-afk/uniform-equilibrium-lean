import UniformEquilibrium.TopLimit

/-! Redirect departures to a reference state and use a finite Cesàro
occupation. It depends continuously on the products, and the stationarity
error is bounded by the exit frequency plus the reciprocal horizon. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

def redirect (C : Finset S) (r t : S) := if t ∈ C then t else r

def point (u : S) (s : S) : ℝ := if s = u then 1 else 0

def advance (G : Game A) (C : Finset S) (r : S) (X : Table A) (π : Law S) : Law S where
  mass t := π.mean (next G X (point t ∘ redirect C r))
  pos t := Law.nonneg _ fun _ => Law.nonneg _ fun s => by
    simp only [Function.comp_apply,point]
    split <;> norm_num
  total := by
    rw [Law.sum]
    simp only [next,Law.sum,Function.comp_apply,point]
    simp [Law.const]

variable (G : Game A) (C : Finset S) (r : S) (X : Table A)

theorem advance_mean (π : Law S) (f : S → ℝ) :
    (advance G C r X π).mean f = π.mean (next G X (f ∘ redirect C r)) := by
  have move {T : Type} [Fintype T] (p : Law T) (g : T → ℝ) (c : ℝ) :
      p.mean g * c = p.mean (fun t => g t * c) := by
    simp only [Law.mean,sum_mul,mul_assoc]
  change (∑ t, π.mean (next G X (point t ∘ redirect C r)) * f t) = _
  simp only [next,move,Law.sum,Function.comp_apply,point,ite_mul,one_mul,zero_mul]
  simp
  rfl

def flow : ℕ → Law S
  | 0 => Discounted.pure r
  | n+1 => advance G C r X (flow n)

def scale (n : ℕ) := 1 / ((n : ℝ)+1)
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def visits (n : ℕ) : Law S where
  mass t := scale n * ∑ k ∈ range (n+1), (flow G C r X k).mass t
  pos t := mul_nonneg (scale_pos n).le (sum_nonneg fun _ _ => Law.pos _ t)
  total := by
    rw [← mul_sum,sum_comm]
    simp only [Law.total,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,scale]
    field_simp

theorem visits_mean (n : ℕ) (f : S → ℝ) :
    (visits G C r X n).mean f =
      scale n * ∑ k ∈ range (n+1), (flow G C r X k).mean f := by
  simp only [Law.mean,visits,mul_assoc,sum_mul,← mul_sum]
  exact congrArg (scale n * ·) sum_comm

theorem visits_support (hr : r ∈ C) (n : ℕ) (s : S) (h : 0 < (visits G C r X n).mass s) :
    s ∈ C := by
  by_contra hn
  have ne : r ≠ s := fun e => hn (e ▸ hr)
  have f (t : S) : point s (redirect C r t) = 0 := by
    by_cases ht : t ∈ C
    · have hne : t ≠ s := fun e => hn (e ▸ ht)
      simp [redirect,point,ht,hne]
    simp [redirect,point,ht,ne]
  have zero (k : ℕ) : (flow G C r X k).mass s = 0 := by
    cases k with
    | zero => simp [flow,Discounted.pure,Ne.symm ne]
    | succ k =>
      have eq : next G X (point s ∘ redirect C r) = fun _ => 0 := by
        funext u
        exact (Law.congr_support _ (fun t _ => f t)).trans (Law.const _ _)
      simp only [flow,advance,eq,Law.const]
  simp [visits,zero] at h

theorem flow_cont (n : ℕ) : Continuous (fun x : Table A => flow G C r x n) := by
  have ind : IsInducing (Law.mass (T := S)) := ⟨rfl⟩
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply ind.continuous_iff.mpr
    refine continuous_pi fun s => ?_
    change Continuous (fun x : Table A => (flow G C r x n).mean (next G x (point s ∘ redirect C r)))
    unfold Law.mean
    refine continuous_finsetSum univ fun u _ => ?_
    exact ((continuous_mass u).comp ih).mul (cont_next (G := G) (point s ∘ redirect C r) u)

theorem visits_cont (n : ℕ) : Continuous (fun x : Table A => visits G C r x n) := by
  have ind : IsInducing (Law.mass (T := S)) := ⟨rfl⟩
  apply ind.continuous_iff.mpr
  refine continuous_pi fun s => ?_
  change Continuous (fun x => scale n * ∑ k ∈ range (n+1), (flow G C r x k).mass s)
  exact continuous_const.mul (continuous_finsetSum (range (n+1)) fun k _ =>
    (continuous_mass s).comp (flow_cont G C r k))

theorem visits_drift (n : ℕ) (f : S → ℝ) :
    (visits G C r X n).mean (next G X (f ∘ redirect C r)) -
      (visits G C r X n).mean f =
      scale n * ((flow G C r X (n+1)).mean f - (flow G C r X 0).mean f) := by
  have eq (k : ℕ) : (flow G C r X k).mean (next G X (f ∘ redirect C r)) =
      (flow G C r X (k+1)).mean f := (advance_mean G C r X _ f).symm
  rw [visits_mean,visits_mean,← mul_sub]
  simp only [eq]
  rw [← sum_sub_distrib,sum_range_sub (fun k => (flow G C r X k).mean f)]

theorem mean_abs_le {T : Type} [Fintype T] (p : Law T) {g h : T → ℝ}
    (cmp : ∀ t, |g t| ≤ h t) : |p.mean g| ≤ p.mean h := by
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
    rw [abs_mul,abs_of_nonneg (p.pos t)]
    exact mul_le_mul_of_nonneg_left (cmp t) (p.pos t))

theorem visits_bound (n : ℕ) (f : S → ℝ) (R : ℝ) (hf : ∀ t, |f t| ≤ R) :
    |(visits G C r X n).mean (next G X f) - (visits G C r X n).mean f| ≤
      2 * R * (scale n + (visits G C r X n).mean (fun s => hazard G C (X s))) := by
  let π := visits G C r X n
  let g := f ∘ redirect C r
  have cmp (t : S) : |f t - g t| ≤ 2 * R * outside C t := by
    by_cases h : t ∈ C
    · simp [g,redirect,h,outside]
    simp only [g,Function.comp_apply,redirect,h,↓reduceIte,outside,mul_one]
    exact (abs_sub _ _).trans (by linarith only [hf t,hf r])
  have hs (s : S) : |next G X f s - next G X g s| ≤ 2 * R * hazard G C (X s) := by
    unfold next hazard
    rw [← Law.sub,← Law.smul]
    exact mean_abs_le _ cmp
  have h₁ := mean_abs_le π hs
  rw [Law.sub,Law.smul] at h₁
  have h₂ : |π.mean (next G X g) - π.mean f| ≤ scale n * (2 * R) := by
    rw [visits_drift,abs_mul,abs_of_pos (scale_pos _)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (scale_pos n).le
    rw [two_mul]
    exact add_le_add (Law.bound _ hf) (Law.bound _ hf)
  exact (abs_sub_le (π.mean (next G X f)) (π.mean (next G X g)) (π.mean f)).trans
    (by change _ ≤ 2 * R * (scale n + π.mean _); linarith only [h₁,h₂])

#print axioms visits_bound
end UE.Game.Top
