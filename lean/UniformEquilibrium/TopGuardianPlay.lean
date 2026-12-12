import UniformEquilibrium.TopGuardian

/-! Compare a product of small independent changes to the unperturbed
row. The estimates hold for every subset of changes already applied. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

structure Rate where
  p : ℝ
  pos : 0 < p
  upper : p ≤ 1

variable (q : Rate)

section
variable {T : Type} [Fintype T]
def mix (x y : Law T) : Law T where
  mass t := (1-q.p) * x.mass t + q.p * y.mass t
  pos t := add_nonneg (mul_nonneg (sub_nonneg.mpr q.upper) (x.pos t))
    (mul_nonneg q.pos.le (y.pos t))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,x.total,y.total]; ring

theorem mix_mean (x y : Law T) (f : T → ℝ) :
    (mix q x y).mean f = (1-q.p) * x.mean f + q.p * y.mean f := by
  simp only [Law.mean,mix,add_mul,mul_assoc,sum_add_distrib,mul_sum]
end

section
omit [Fintype S]

def hybrid (x y : Mix A s) (H : Finset I) : Mix A s :=
  fun i => if i ∈ H then mix q (x i) (y i) else x i

omit [Fintype I] in
theorem hybrid_cont (f : Mix A s → Mix A s) (hf : Continuous f) (H : Finset I) :
    Continuous (fun x => hybrid q (f x) x H) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ H
  · have ind : IsInducing (Law.mass (T := A s i)) := ⟨rfl⟩
    refine ind.continuous_iff.mpr (continuous_pi fun d => ?_)
    simp only [Function.comp_apply,hybrid,hi,↓reduceIte,mix]
    exact (continuous_const.mul
      ((continuous_mass d).comp ((continuous_apply i).comp hf))).add
      (continuous_const.mul ((continuous_mass d).comp (continuous_apply i)))
  simp only [hybrid,hi,↓reduceIte]
  exact (continuous_apply i).comp hf

theorem hybrid_step (x y : Mix A s) (H : Finset I) (j : I) (hj : j ∉ H) (f : Joint A s → ℝ) :
    (joint (hybrid q x y (insert j H))).mean f =
      (1-q.p) * (joint (hybrid q x y H)).mean f +
        q.p * (y j).mean (fun d => (play j (hybrid q x y H) d).mean f) := by
  have same (i : I) (hi : i ≠ j) : hybrid q x y (insert j H) i = hybrid q x y H i := by
    simp [hybrid,hi]
  rw [disintegrate j,disintegrate j (hybrid q x y H)]
  simp only [play_congr j same]
  rw [show hybrid q x y (insert j H) j = mix q (x j) (y j) by simp [hybrid],
    show hybrid q x y H j = x j by simp [hybrid,hj],mix_mean]

theorem hybrid_bound (x y : Mix A s) (H : Finset I) (j : I) (d : A s j)
    (f : Joint A s → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) :
    |(play j (hybrid q x y H) d).mean f - (play j x d).mean f| ≤
      Fintype.card I * (q.p * (2*B)) := by
  unfold play
  refine tilt_product _ _ ?_ f hf
  intro i g hg
  by_cases he : i = j
  · subst i
    rw [Function.update_self,Function.update_self,sub_self,abs_zero]
    exact mul_nonneg q.pos.le (by positivity)
  rw [Function.update_of_ne he,Function.update_of_ne he]
  unfold hybrid
  split
  · rw [mix_mean,show (1-q.p) * (x i).mean g + q.p * (y i).mean g - (x i).mean g =
        q.p * ((y i).mean g - (x i).mean g) by ring,abs_mul,abs_of_pos q.pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith only [(y i).bound hg,(x i).bound hg])) q.pos.le
  rw [sub_self,abs_zero]
  exact mul_nonneg q.pos.le (by positivity)

theorem hybrid_close (x y : Mix A s) (H : Finset I) (j : I) (d : A s j)
    {f g : Joint A s → ℝ} {B δ : ℝ} (hB : 0 ≤ B) (hg : ∀ a, |g a| ≤ B)
    (h : ∀ a, |f a - g a| ≤ δ) :
    |(play j (hybrid q x y H) d).mean f - (play j x d).mean g| ≤
      δ + Fintype.card I * (q.p * (2*B)) := by
  exact (abs_sub_le _ _ _).trans
    (add_le_add (mean_dist _ h) (hybrid_bound q x y H j d _ B hB hg))

end

theorem small_rate (I : Type) [Fintype I] (B : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ q : Rate, Fintype.card I * (q.p * (2*B)) ≤ u / 8 := by
  have tend : Tendsto (fun n => (Fintype.card I : ℝ) * (scale n * (2*B))) atTop (𝓝 0) := by
    simpa using (scale_limit.mul_const (2*B)).const_mul (Fintype.card I : ℝ)
  obtain ⟨n,h,h'⟩ := ((tend.eventually (ge_mem_nhds (by positivity : 0 < u/8))).and
    (scale_limit.eventually (ge_mem_nhds zero_lt_one))).exists
  exact ⟨⟨scale n,scale_pos n,h'⟩,h⟩

#print axioms hybrid_close
end UE.Game.Guardian
