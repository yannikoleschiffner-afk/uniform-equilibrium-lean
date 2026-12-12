import UniformEquilibrium.TopGuardianController

/-! A player with only one available internal action at a tight
coordinate is protected against any one opponent. In particular every
controller corner preserves that tight coordinate. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}

theorem one_change {j : I} (r : A s j) (x : Mix A s) (f : Joint A s → ℝ)
    (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play j z d).mean f)
    (fix : x j = Discounted.pure r)
    (strict : ∀ d, d ≠ r → (play j x d).mean f < 0)
    (low : (joint x).mean f ≤ 0) :
    ∀ i, i ≠ j → ∀ d, 0 ≤ (play i x d).mean f := by
  have out : ∀ᶠ n in atTop, ∀ b : A s j, b ≠ r → (play j x b).mean f < -scale n := by
    refine eventually_all.mpr fun b => ?_
    by_cases h : b = r
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show (play j x b).mean f < -(0:ℝ)
        by simpa using strict b h))).mono fun _ hh _ => hh
  obtain ⟨n,hn⟩ := out.exists
  let B := ∑ a, |f a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |f a| ≤ B :=
    single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B (scale_pos n)
  intro i hi d
  let y := Function.update x i (Discounted.pure d)
  let z := hybrid q x y (insert i ∅)
  obtain ⟨b,hb'⟩ := best z
  have he : b = r := by
    by_contra hn'
    have h : (play j z b).mean f - (play j x b).mean f ≤ scale n / 8 :=
      le_of_abs_le ((hybrid_bound q x y _ j b f B hB hb).trans hq)
    linarith only [hn b hn',h,hb',scale_pos n]
  have hz : z j = Discounted.pure b := by simp [z,hybrid,Ne.symm hi,he,fix]
  have hzero : hybrid q x y ∅ = x := by funext l; simp [hybrid]
  have hh : 0 ≤ (joint z).mean f := by
    unfold play at hb'
    rwa [← hz,Function.update_eq_self] at hb'
  unfold z at hh
  rw [hybrid_step q x y ∅ i (notMem_empty _),hzero,
    show y i = Discounted.pure d from Function.update_self _ _ _,pure_mean] at hh
  apply nonneg_of_mul_nonneg_right _ q.pos
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr q.upper) low]

variable [Fintype S] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ}

theorem noncontroller_contact (hm : Converges G m) (a : Joint A s) (k j : I)
    (hj : j ≠ k) (hs : m s j = c j) (D : Finset (A s k))
    (low : ∀ d ∈ D, reference G m c s j (Function.update a k d) ≤ 0)
    (x : Mix A s) (hi : Internal k D x)
    (strict : ∀ d, d ≠ a j →
      (play j (baseline a k x) d).mean (reference G m c s j) < 0) :
    (∀ i, i ≠ j → ∀ d, 0 ≤ (play i (baseline a k x) d).mean (reference G m c s j)) ∧
    ∀ d ∈ D, reference G m c s j (Function.update a k d) = 0 := by
  have lo : (joint (baseline a k x)).mean (reference G m c s j) ≤ 0 := by
    rw [baseline_mean]
    exact ((x k).mono_support fun d hd => low d (hi d hd)).trans ((x k).const _).le
  have h := one_change (a j) _ _ (guaranteed hm hs)
    (baseline_other _ _ _ _ hj) strict lo
  refine ⟨h,fun d hd => (low d hd).antisymm ?_⟩
  simpa only [at_corner] using h k (Ne.symm hj) d

#print axioms noncontroller_contact
end UE.Game.Guardian
