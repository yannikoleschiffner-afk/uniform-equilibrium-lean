import UniformEquilibrium.TopFlow
import UniformEquilibrium.Discounted

/-! A discounted comparison at a parameter proportional to a player's
occupation shortfall. Subtract the entire vector of punishment values,
so the correction is uniformly small also at exterior successors. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) (C : Finset S) (r : S) (c : I → ℝ)

def short (n : ℕ) (X : Table A) (i : I) :=
  max 0 (c i - (visits G C r X n).mean (reward G X i))

theorem short_nonneg (n : ℕ) (X : Table A) (i : I) : 0 ≤ short G C r c n X i :=
  le_max_left _ _

theorem short_le (hc : ∀ i, |c i| ≤ G.B) (n : ℕ) (X : Table A) (i : I) :
    short G C r c n X i ≤ 2*G.B := by
  have h := (visits G C r X n).bound (reward_bound G X i)
  exact max_le (by linarith [G.nonneg]) (by linarith [(abs_le.mp h).1,(abs_le.mp (hc i)).2])

theorem short_cont (n : ℕ) (i : I) : Continuous (fun X => short G C r c n X i) := by
  unfold short Law.mean
  refine continuous_const.max (continuous_const.sub (continuous_finsetSum univ ?_))
  intro s _
  exact ((continuous_mass s).comp (visits_cont G C r n)).mul (cont_reward i s)

def rate (n : ℕ) (X : Table A) (i : I) := scale n * short G C r c n X i

theorem rate_nonneg (n : ℕ) (X : Table A) (i : I) : 0 ≤ rate G C r c n X i :=
  mul_nonneg (scale_pos n).le (short_nonneg _ _ _ _ _ _ _)

theorem rate_cont (n : ℕ) (i : I) : Continuous (fun X => rate G C r c n X i) :=
  continuous_const.mul (short_cont _ _ _ _ n i)

theorem rate_excess (n : ℕ) (X : Table A) (i : I) :
    rate G C r c n X i * ((visits G C r X n).mean (reward G X i) - c i) =
      -(scale n * short G C r c n X i ^ 2) := by
  unfold rate short
  rcases le_total 0 (c i - (visits G C r X n).mean (reward G X i)) with h | h
  · rw [max_eq_right h]
    ring
  rw [max_eq_left h]
  ring

variable [∀ s i, Nonempty (A s i)]
variable (m : S → I → ℝ)
def Converges : Prop := ∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))

def bias (i : I) (γ : ℝ) (s : S) : ℝ := if 0 < γ then value G i γ s - m s i else 0

theorem bias_cont (hm : Converges G m) (i : I) (s : S) :
    Continuous (fun γ => bias G m i γ s) := by
  apply continuous_iff_continuousAt.mpr
  intro γ
  rcases lt_trichotomy γ 0 with neg | rfl | pos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds neg] with δ hd
    exact (ite_eq_right (not_lt.mpr hd.le)).symm
  · apply Metric.continuousAt_iff.mpr
    intro e he
    obtain ⟨d,hd,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_pi_nhds.mp (hm i) s) e he
    refine ⟨d,hd,?_⟩
    intro δ hδ
    simp only [bias,lt_self_iff_false,↓reduceIte,Real.dist_eq,sub_zero]
    split
    · next hpos =>
      simpa only [Real.dist_eq] using h (show δ ∈ Set.Ioi (0 : ℝ) from hpos) hδ
    simpa using he
  · have h := (((continuous_apply s).continuousAt.comp
      (continuousAt_value G i pos))).sub (continuousAt_const (y := m s i))
    refine h.congr ?_
    filter_upwards [lt_mem_nhds pos] with δ hd
    exact (ite_eq_left hd).symm

theorem bias_small (hm : Converges G m) (hc : ∀ i, |c i| ≤ G.B)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ X i s, |bias G m i (rate G C r c n X i) s| ≤ e := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i s, ∀ X,
      |bias G m i (rate G C r c n X i) s| ≤ e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    obtain ⟨δ,pδ,hd⟩ := Metric.continuousAt_iff.mp
      ((bias_cont G m hm i s).continuousAt (x := 0)) e he
    have tend : Tendsto (fun n => scale n * (2*G.B)) atTop (𝓝 0) := by
      simpa using scale_limit.mul_const (2*G.B)
    filter_upwards [tend.eventually (gt_mem_nhds pδ)] with n hn X
    have h : dist (rate G C r c n X i) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (rate_nonneg _ _ _ _ _ _ _)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (short_le G C r c hc n X i)
        (scale_pos n).le) hn
    have hz : bias G m i 0 s = 0 := by simp [bias]
    simpa only [hz,Real.dist_eq,sub_zero] using (hd h).le
  exact hh.mono fun _ h X i s => h i s X

def adjustment (s : S) (i : I) (γ : ℝ) (a : Joint A s) :=
  (G.move s a).mean (bias G m i γ) + γ * (G.reward s a i - c i)

theorem adjustment_small (hm : Converges G m) (hc : ∀ i, |c i| ≤ G.B)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ X s i a,
      |adjustment G c m s i (rate G C r c n X i) a| ≤ 2*e := by
  have tend : Tendsto (fun n => scale n * (2*G.B) * (2*G.B)) atTop (𝓝 0) := by
    simpa using (scale_limit.mul_const (2*G.B)).mul_const (2*G.B)
  filter_upwards [bias_small G C r c m hm hc he, tend.eventually (ge_mem_nhds he)]
    with n hn ht X s i a
  refine (abs_add_le _ _).trans ?_
  rw [two_mul e,abs_mul,abs_of_nonneg (rate_nonneg _ _ _ _ _ _ _)]
  refine add_le_add (Law.bound _ (hn X i)) (le_trans ?_ ht)
  have h := short_le G C r c hc n X i
  have hB := G.nonneg
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (scale_pos n).le)
    ((abs_sub _ _).trans (by linarith [G.bounded s a i,hc i])) (abs_nonneg _)
    (mul_nonneg (scale_pos n).le (by positivity))

theorem comparison (hm : Converges G m) (s : S) (hs : m s = c)
    (i : I) (γ : ℝ) (hγ : 0 ≤ γ) (y : Mix A s) :
    ∃ d : A s i, (1+γ) * bias G m i γ s ≤
      (play i y d).mean (fun a => (G.move s a).mean (fun t => m t i)) - c i +
      (play i y d).mean (adjustment G c m s i γ) := by
  rcases hγ.eq_or_lt with rfl | hp
  · obtain ⟨d,hd⟩ := (row_of_tendsto G i (hm i) s).2 y
    rw [hs] at hd
    refine ⟨d,?_⟩
    unfold adjustment bias
    simp only [lt_self_iff_false,↓reduceIte,zero_mul,add_zero,one_mul,Law.const]
    exact sub_nonneg.mpr hd
  obtain ⟨d,hd⟩ := (value_row G i hp s).2 y
  refine ⟨d,?_⟩
  have eq : bias G m i γ = fun t => value G i γ t - m t i := by
    funext t
    exact ite_eq_left hp
  simp only [eq,hs]
  unfold payoff at hd
  unfold adjustment
  rw [eq]
  simp only [Law.add,Law.sub,Law.smul,Law.const] at hd ⊢
  linarith only [hd]


#print axioms comparison
end UE.Game.Top
