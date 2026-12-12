import UniformEquilibrium.Occupation

/-! Finite-horizon estimates for honest play and arbitrary unilateral
deviations. The induction includes the stage at which a score crosses
its threshold. Unsupported moves are handled before their successors
are revealed. -/
noncomputable section
namespace UE.Game
open Finset Filter UE.Discounted
open scoped Classical

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

namespace Occupation.Plan
variable (P : Plan G m b ρ) (U : Punish G m ρ) (Z : Barrier ρ P.L)

theorem honest (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    n * (b i - ρ) + P.lo q s i - P.K - n * P.cost Z univ w ≤
      total G s (P.policy U q w) i n := by
  induction n generalizing q s w with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_zero,total,range_zero,sum_empty]
    exact sub_nonpos.mpr (abs_le.mp (P.lower _ _ _)).2
  | succ n ih =>
    let x := P.mix q s
    let C := fun a => P.cost Z univ (P.advance q w s a)
    let R := fun a => G.reward s a i + (G.move s a).mean
      (fun t => P.lo (P.step q s a) t i)
    have hC : (joint x).mean C ≤ P.cost Z univ w :=
      P.cost_mean Z hρ q hw s univ x (fun _ _ => rfl)
    have hR : P.lo q s i + b i - ρ ≤ (joint x).mean R := P.drift_lo q s hv i
    have hc := P.cost_nonneg Z univ (w := w) fun j =>
      (neg_nonpos.mpr P.L_nonneg).trans (hw j)
    rw [total_step,policy_first]
    calc
      _ ≤ (joint x).mean (fun a =>
            n * (b i - ρ) + R a - P.K - n * C a) := by
        rw [Law.sub, Law.sub, Law.add, Law.const, Law.const, Law.smul, Nat.cast_succ]
        linarith only [hR, hc, mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ _ := by
        refine Law.mono_support _ fun a ha => ?_
        have htail (t : S) (ht : 0 < (G.move s a).mass t) :
            n * (b i - ρ) + P.lo (P.step q s a) t i - P.K - n * C a ≤
              total G t (after (P.policy U q w) s a) i n := by
          rcases P.alarm_on q w s a ha with ⟨eq,h⟩ | ⟨j,eq,h⟩
          · rw [P.policy_continue U q w s a eq]
            exact ih _ _ (P.stay q s hv a ha t ht) _ h
          · have hcharge : 2 * G.B ≤ C a :=
              P.cost_cross Z univ (P.advance_lower hρ q hw s a) (mem_univ j) h
            have bad : b i - ρ - C a ≤ -G.B := by
              linarith only [hρ,hcharge,(abs_le.mp (bb i)).2]
            have low := (abs_le.mp (total_bound (G := G) t
              (after (P.policy U q w) s a) i n)).1
            linarith only [low, (abs_le.mp (P.lower (P.step q s a) t i)).2,
              mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α := ℝ) n)]
        have h := (G.move s a).mono_support htail
        rw [Law.sub, Law.sub, Law.add, Law.const, Law.const, Law.const] at h
        dsimp only [R]
        linarith only [h]

def margin := U.C + P.K + P.L + 2 * G.B

theorem enough (q : P.Q) (s : S) (i : I) {w : ℝ} (hw : -P.L ≤ w) :
    U.C + 2 * G.B ≤ P.hi q s i + w + P.margin U := by
  unfold margin
  linarith only [(abs_le.mp (P.upper q s i)).1, hw]

/-- At a supported move the same continuation estimate covers survival,
correct detection and the selection of a different player. -/
theorem tail (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (ih : ∀ q s, P.valid q s → ∀ w : I → ℝ, (∀ j, 0 ≤ w j) →
      ∀ ν, Deviation (P.policy U q w) ν i →
      total G s ν i n ≤ n * (b i + 2*ρ) + P.hi q s i + w i + P.margin U +
        n * P.cost Z (univ.erase i) w)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (τ : Profile A) (hd : Deviation (P.policy U q w) τ i)
    (a : Joint A s) (ha : 0 < (joint (P.mix q s)).mass a)
    (t : S) (ht : 0 < (G.move s a).mass t) :
    total G t (after τ s a) i n ≤ n * (b i + 2*ρ) + P.hi (P.step q s a) t i +
      P.advance q w s a i + P.margin U +
      n * P.cost Z (univ.erase i) (P.advance q w s a) := by
  have ne := P.stay q s hv a ha t ht
  have dev := dev_after hd s a
  rcases P.alarm_on q w s a ha with ⟨eq,h⟩ | ⟨j,eq,h⟩
  · rw [P.policy_continue U q w s a eq] at dev
    exact ih _ _ ne _ h _ dev
  have hB := G.nonneg
  have hh := P.advance_lower hρ q hw s a
  have he := P.enough U (P.step q s a) t i (hh i)
  have hn := Nat.cast_nonneg (α := ℝ) n
  by_cases hj : j = i
  · subst j
    rw [P.policy_stop U q w s a i eq] at dev
    have hm : m t i + ρ ≤ b i + 2 * ρ := by linarith [P.floor _ _ ne i]
    have hc := P.cost_nonneg Z (univ.erase i) hh
    linarith only [U.bound t i _ dev n, he, hB, mul_nonneg hn hc, mul_le_mul_of_nonneg_left hm hn]
  · have hc := P.cost_cross Z (univ.erase i) hh (mem_erase.mpr ⟨hj,mem_univ j⟩) h
    have bad : G.B ≤ b i + 2 * ρ + P.cost Z (univ.erase i) (P.advance q w s a) := by
      linarith only [hρ, hc, (abs_le.mp (bb i)).1]
    linarith only [(abs_le.mp (total_bound (G := G) t (after τ s a) i n)).2,
      U.nonneg, hB, he, mul_le_mul_of_nonneg_left bad hn]

theorem deviation (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (τ : Profile A) (hd : Deviation (P.policy U q w) τ i) :
    total G s τ i n ≤ n * (b i + 2*ρ) + P.hi q s i + w i + P.margin U +
      n * P.cost Z (univ.erase i) w := by
  induction n generalizing q s w τ with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,add_zero,total,range_zero,sum_empty]
    have he := P.enough U q s i ((neg_nonpos.mpr P.L_nonneg).trans (hw i))
    linarith only [he, U.nonneg, G.nonneg]
  | succ n ih =>
    let x := P.mix q s
    let J := univ.erase i
    let C := fun a => P.cost Z J (P.advance q w s a)
    let f := fun a : Joint A s => G.reward s a i + (G.move s a).mean
      (fun t => total G t (after τ s a) i n)
    let y : Mix A s := fun j => τ j [] s
    have same (j : I) (hj : j ≠ i) : y j = x j := by
      dsimp only [y]
      rw [hd j hj]
      rfl
    have hc := P.cost_nonneg Z J (w := w) fun j =>
      (neg_nonpos.mpr P.L_nonneg).trans (hw j)
    have hn := Nat.cast_nonneg (α := ℝ) n
    rw [total_step]
    change (joint y).mean f ≤ _
    refine mixed_le i (y := x) same ?_
    intro d
    let μ := play i x d
    have hC : μ.mean C ≤ P.cost Z J w :=
      P.cost_mean Z hρ q hw s J (Function.update x i (Discounted.pure d))
        (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
    change μ.mean f ≤ _
    rcases (x i).pos d |>.eq_or_lt with off | on
    · let g := fun a : Joint A s => (G.move s a).mean fun t => m t i
      have hg : μ.mean g ≤ b i + ρ := P.safe q s hv i d
      calc
        _ ≤ μ.mean (fun a => G.B + (n * (g a + ρ) + U.C)) := by
          refine Law.mono_support _ fun a ha =>
            add_le_add (abs_le.mp (G.bounded s a i)).2 ?_
          have dev := dev_after hd s a
          rw [P.policy_stop U q w s a i (P.alarm_off q w s i d off.symm a ha)] at dev
          have h := (G.move s a).mono (fun t => U.bound t i _ dev n)
          rw [Law.add, Law.smul, Law.add, Law.const, Law.const] at h
          exact h
        _ ≤ _ := by
          rw [Law.add, Law.const, Law.add, Law.smul, Law.add, Law.const, Law.const,
            Nat.cast_succ]
          have he := P.enough U q s i ((neg_nonpos.mpr P.L_nonneg).trans (hw i))
          unfold J at hc
          linarith only [mul_le_mul_of_nonneg_left hg hn, he, hc, mul_nonneg hn hc,
            (abs_le.mp (bb i)).1, hρ]
    · have hR : μ.mean (P.outcome q s i) - P.score q s i d ≤
          P.hi q s i + b i + ρ := by
        have h : (joint x).mean (P.outcome q s i) ≤ P.hi q s i + b i + ρ :=
          P.drift_hi q s hv i
        unfold score
        exact (sub_sub_cancel _ _).le.trans h
      calc
        _ ≤ μ.mean (fun a => n * (b i + 2*ρ) + P.outcome q s i a +
              (w i + ρ - P.score q s i d) + P.margin U + n * C a) := by
          refine Law.mono_support _ fun a ha => ?_
          have ha' := P.supported q s i d on a ha
          have h := (G.move s a).mono_support (P.tail U Z hρ bb i n ih q s hv w hw τ hd a ha')
          rw [Law.add, Law.add, Law.add, Law.add, Law.const, Law.const, Law.const,
            Law.const, advance, (play_pos ha).1] at h
          dsimp only [f,C,J,outcome]
          linarith only [h]
        _ ≤ _ := by
          rw [Law.add, Law.add, Law.add, Law.add, Law.const, Law.const, Law.const,
            Law.smul, Nat.cast_succ]
          unfold J at hc hC
          linarith only [hR, hc, mul_le_mul_of_nonneg_left hC hn]

#print axioms honest
#print axioms deviation


theorem budget (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ J : Finset I, P.cost Z J (fun _ => M) ≤ ρ := by
  let M := 2 * G.B * Fintype.card I * Z.D / ρ
  have hd : 0 < Z.D := P.L_nonneg.trans_lt Z.pos
  have hB := G.nonneg
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hM,fun J => ?_⟩
  simp only [cost, exposure, risk, sum_const, nsmul_eq_mul, ← mul_div_assoc]
  rw [div_le_iff₀ (by positivity : 0 < Z.D + M)]
  have upper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ J))
      (show 0 ≤ 2 * G.B by positivity)) hd.le
  have eq : ρ * M = 2 * G.B * Fintype.card I * Z.D := mul_div_cancel₀ _ hρ.ne'
  linarith only [upper, eq, mul_nonneg hρ.le hd.le]

theorem anchor (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (q : P.Q) (s : S)
    (hv : P.valid q s) (hcap : G.Cap m) {e : ℝ} (he : 3 * ρ < e) :
    G.Anchor s b e := by
  obtain ⟨U⟩ := punish_exists hcap hρ
  obtain ⟨Z⟩ := barrier_exists hρ P.L_nonneg
  obtain ⟨M,hM,small⟩ := P.budget Z hρ
  let w : I → ℝ := fun _ => M
  let C := 2 * P.K + M + P.margin U
  have ep : 0 < e - 3*ρ := sub_pos.mpr he
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (e - 3*ρ))
  refine ⟨P.policy U q w, N+1, Nat.succ_pos _, ?_⟩
  intro n hn i
  have h0 : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hn
  have big : C ≤ (n : ℝ) * (e - 3*ρ) :=
    (div_le_iff₀ ep).mp (hN.le.trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn)))
  unfold C at big
  have km : 0 ≤ P.margin U := by
    have := P.nonneg
    have := P.L_nonneg
    have := G.nonneg
    have := U.nonneg
    unfold margin
    positivity
  constructor
  · have lo := P.honest U Z hρ bb i n q s hv w (fun _ => hM)
    have sm : P.cost Z univ w ≤ ρ := small _
    rw [← sub_le_iff_le_add,avg,le_div_iff₀ h0]
    change _ ≤ total G s _ i n
    linarith only [lo, mul_le_mul_of_nonneg_left sm h0.le, hM, km, big,
      (abs_le.mp (P.lower q s i)).1, mul_nonneg h0.le hρ.le]
  · intro τ hd
    have hi := P.deviation U Z hρ bb i n q s hv w (fun _ => hM) τ hd
    have sm : P.cost Z (univ.erase i) w ≤ ρ := small _
    rw [avg,div_le_iff₀ h0]
    change total G s _ i n ≤ _
    dsimp only [w] at hi sm
    linarith only [hi, mul_le_mul_of_nonneg_left sm h0.le, big,
      (abs_le.mp (P.upper q s i)).2, P.nonneg]

#print axioms anchor
end Occupation.Plan

/-- Sufficient local conditions: arbitrarily accurate plans at one fixed
reward and a punishment value for each state and player. -/
theorem occupation_statewise (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (s : S)
    (cap : G.Cap m) (bb : ∀ i, |b i| ≤ G.B)
    (plans : ∀ ρ : ℝ, 0 < ρ → ∃ P : Occupation.Plan G m b ρ, ∃ q, P.valid q s) :
    G.Statewise s := by
  intro e he
  have pos : 0 < e / 4 := by positivity
  obtain ⟨P,q,hq⟩ := plans _ pos
  exact ⟨b,bb,P.anchor pos bb q s hq cap (by linarith)⟩

#print axioms occupation_statewise
end UE.Game
