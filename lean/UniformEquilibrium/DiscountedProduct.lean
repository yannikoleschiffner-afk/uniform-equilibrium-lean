import UniformEquilibrium.Game

/-! Independent mixtures at a single state. Player i's marginal may be
left in the product when optimizing over the opponents: replacing it
with a pure action makes the payoff independent of its initial value. -/
noncomputable section
namespace UE.Discounted
open Finset Topology
variable {T : Type} [Fintype T]

open Classical in
def pure (d : T) : Law T where
  mass a := if a = d then 1 else 0
  pos a := by split <;> simp
  total := by simp

theorem pure_mean (d : T) (f : T → ℝ) : (pure d).mean f = f d := by
  classical
  simp [Law.mean, pure]

/-- Probability vectors have the subspace topology of their mass coordinates. -/
scoped instance : TopologicalSpace (Law T) := TopologicalSpace.induced Law.mass inferInstance

theorem continuous_mass (a : T) : Continuous (fun p : Law T => p.mass a) :=
  (continuous_apply a).comp (show Continuous (Law.mass (T := T)) from continuous_induced_dom)

theorem mass_le_one (p : Law T) (a : T) : p.mass a ≤ 1 :=
  (single_le_sum (f := p.mass) (fun b _ => p.pos b) (mem_univ a)).trans_eq p.total

scoped instance : CompactSpace (Law T) := by
  have induced : IsInducing (Law.mass (T := T)) := ⟨rfl⟩
  let box : Set (T → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have sumClosed : IsClosed {m : T → ℝ | ∑ a, m a = 1} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  have eq : Law.mass '' (Set.univ : Set (Law T)) = box ∩ {m | ∑ a, m a = 1} := by
    ext m
    constructor
    · rintro ⟨p, _, rfl⟩
      exact ⟨fun a _ => ⟨p.pos a, mass_le_one p a⟩, p.total⟩
    · rintro ⟨hm, hsum⟩
      exact ⟨⟨m, fun a => (hm a (Set.mem_univ _)).1, hsum⟩, Set.mem_univ _, rfl⟩
  refine ⟨induced.isCompact_iff.mpr ?_⟩
  rw [eq]
  exact hc.inter_right sumClosed

variable {I S : Type} [Fintype I] [DecidableEq I]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Mix (s : S) := ∀ j, Law (A s j)

variable {A} {s : S}

def joint (y : Mix A s) : Law (Joint A s) where
  mass a := ∏ j, (y j).mass (a j)
  pos a := prod_nonneg fun j _ => (y j).pos (a j)
  total := by
    rw [← Fintype.prod_sum (fun j => (y j).mass)]
    simp only [Law.total, prod_const_one]

theorem joint_profile (σ : Profile A) (h : History A) (u : S) :
    joint (A := A) (s := u) (fun j => σ j h u) = productLaw σ h u := rfl

def play (i : I) (y : Mix A s) (d : A s i) : Law (Joint A s) :=
  joint (Function.update y i (pure d))

theorem play_congr (i : I) {y z : Mix A s} (h : ∀ j, j ≠ i → y j = z j) (d : A s i) :
    play i y d = play i z d := by
  apply congrArg joint
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, h j hj]

open Classical in
theorem play_mass (i : I) (y : Mix A s) (d : A s i) (a : Joint A s) :
    (play i y d).mass a =
      (if a i = d then 1 else 0) * ∏ j ∈ univ.erase i, (y j).mass (a j) := by
  change (∏ j, (Function.update y i (pure d) j).mass (a j)) = _
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  apply congrArg ((pure d).mass (a i) * ·)
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Conditional independence gives a mixture of pure responses, even for
zero-probability actions. -/
theorem disintegrate (i : I) (y : Mix A s) (f : Joint A s → ℝ) :
    (joint y).mean f = (y i).mean fun d => (play i y d).mean f := by
  classical
  unfold Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun d a =>
    (y i).mass d * ((play i y d).mass a * f a))]
  refine sum_congr rfl fun a _ => ?_
  have eq : (joint y).mass a =
      (y i).mass (a i) * ∏ j ∈ univ.erase i, (y j).mass (a j) :=
    (mul_prod_erase univ (fun j => (y j).mass (a j)) (mem_univ i)).symm
  simp [eq, play_mass, ite_mul, mul_ite, mul_assoc]

theorem mixed_le (i : I) {y z : Mix A s} (h : ∀ j, j ≠ i → z j = y j)
    {f : Joint A s → ℝ} {M : ℝ} (hb : ∀ d, (play i y d).mean f ≤ M) :
    (joint z).mean f ≤ M := by
  rw [disintegrate i]
  refine le_trans ?_ ((z i).const M).le
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ ((z i).pos d)
  change (play i z d).mean f ≤ M
  rw [play_congr i h d]
  exact hb d

theorem continuous_joint_mean (f : Joint A s → ℝ) :
    Continuous (fun y : Mix A s => (joint y).mean f) := by
  apply continuous_finsetSum
  intro a _
  refine Continuous.mul ?_ continuous_const
  apply continuous_finsetProd
  exact fun j _ => (continuous_mass (a j)).comp (continuous_apply j)

theorem continuous_play_mean (i : I) (f : Joint A s → ℝ) (d : A s i) :
    Continuous (fun y : Mix A s => (play i y d).mean f) :=
  (continuous_joint_mean f).comp (continuous_id.update i continuous_const)

#print axioms disintegrate
#print axioms mixed_le
end UE.Discounted
