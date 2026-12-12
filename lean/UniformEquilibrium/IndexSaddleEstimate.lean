import UniformEquilibrium.NestedBounds
import UniformEquilibrium.TopGuardianCertificate

/-! Local estimates for a saddle rectangle. A supported outside action costs
a positive amount of hazard per unit probability. Consequently an error
coefficient tending to zero times its probability is negligible relative
to the hazard. -/
noncomputable section
namespace UE.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

section
variable {Y : Type} {p f g : Y → ℝ} {l : Filter Y}

def Lower (l : Filter Y) (p f : Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in l, -ε * p y ≤ f y

theorem Lower.zero (hp : ∀ y, 0 ≤ p y) : Lower l p (fun _ => 0) :=
  fun _ he => Eventually.of_forall fun y => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr he.le) (hp y)

theorem Lower.add (hf : Lower l p f) (hg : Lower l p g) : Lower l p (fun y => f y + g y) := by
  intro ε he
  filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with y h₁ h₂
  linarith

theorem Lower.sum {J : Type} (hp : ∀ y, 0 ≤ p y) (Z : Finset J)
    {F : J → Y → ℝ} (h : ∀ j ∈ Z, Lower l p (F j)) :
    Lower l p (fun y => ∑ j ∈ Z, F j y) := by
  induction Z using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lower.zero (l := l) hp)
  | @insert j Z hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hn => h _ (Finset.mem_insert_of_mem hn))

theorem Lower.mono (hf : Lower l p f) (h : ∀ᶠ y in l, f y ≤ g y) : Lower l p g := by
  intro ε he
  exact ((hf _ he).and h).mono fun _ hh => hh.1.trans hh.2

theorem Lower.comp {X : Type} {u : X → Y} {k : Filter X} (hf : Lower l p f) (h : Tendsto u k l) :
    Lower k (fun x => p (u x)) (fun x => f (u x)) :=
  fun ε he => h.eventually (hf ε he)

theorem Lower.smul (hf : Lower l p f) {c : ℝ} (hc : 0 < c) : Lower l p (fun y => c * f y) := by
  intro ε he
  filter_upwards [hf _ (div_pos he hc)] with y hy
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hy hc.le)
end

structure Wall (G : Game A) (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) : Prop where
  unique : ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  stay : ∀ y : Joint A s, (∀ i, y i ∈ M i) → ∀ t, 0 < (G.move s y).mass t → t ∈ C
  exit : ∀ y : Joint A s, (∀ i, y i ∈ M i) → ∀ i d, d ∉ M i →
    ∃ t ∉ C, 0 < (G.move s (Function.update y i d)).mass t

namespace Wall
variable (W : Wall G C s M)
include W

theorem stays (hx : x ∈ rectangle M) : G.Stays C x := by
  intro t ht
  by_contra hn
  change 0 < (joint x).mean _ at ht
  exact ht.not_ge (((joint x).mono_support (g := fun _ => 0) fun y hy =>
    le_of_not_gt fun h => hn (W.stay y (fun i => hx _ _ (supported_coord hy i)) t h)).trans
      ((joint x).const _).le)

theorem internal (h : T.Sound m η α C) (hx : x ∈ rectangle M)
    (i : I) (d : A s i) (hd : d ∈ M i) : T.score G s x i d = 0 := by
  refine h.zero (W.stays hx) (W.stays ?_)
  intro j b hb
  by_cases hj : j = i
  · subst j
    by_cases he : b = d
    · exact he.symm ▸ hd
    simp [Discounted.pure,he] at hb
  rw [Function.update_of_ne hj] at hb
  exact hx _ _ hb

def risk (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) :=
  (play i x d).mean fun y => (G.move s y).mean (outside C)

theorem exposed (hx : x ∈ rectangle M) {i : I} {d : A s i} (hd : d ∉ M i) :
    0 < risk G C x i d := by
  obtain ⟨y,hy⟩ := (joint x).some_mass
  obtain ⟨t,ht,ht'⟩ := W.exit y (fun j => hx _ _ (supported_coord hy j)) i d hd
  let z := Function.update y i d
  let v := Function.update x i (Discounted.pure d)
  have hz : 0 < (joint v).mass z := by
    refine prod_pos fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [v,z,Discounted.pure]
    simp only [z,v,Function.update_of_ne hj]
    exact supported_coord hy j
  have he : 0 < (transition G v).mass t := reachable hz ht'
  have eq : risk G C x i d = hazard G C v := (transition_mean (G := G) v (outside C)).symm
  rw [eq]
  exact lt_of_not_ge fun hn => ht (hazard_closed hn t he)

omit W in
theorem risk_bound (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) :
    (x i).mass d * risk G C x i d ≤ hazard G C x := by
  rw [hazard,transition_mean,disintegrate i]
  exact single_le_sum (f := fun b => (x i).mass b * risk G C x i b)
    (fun b _ => mul_nonneg ((x i).pos b) (Law.nonneg _ fun _ =>
      Law.nonneg _ fun _ => by unfold outside; split <;> norm_num)) (mem_univ d)

theorem confined (hx : x ∈ rectangle M) :
    ∀ᶠ y in 𝓝 x, hazard G C y = 0 → y ∈ rectangle M := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i d, d ∉ M i → 0 < risk G C y i d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
    exact (continuous_play_mean i (fun y => (G.move s y).mean (outside C)) d).continuousAt.eventually
      (lt_mem_nhds (W.exposed hx hd))
  filter_upwards [he] with y hy hz i d hp
  by_contra hn
  exact (mul_pos hp (hy i d hn)).not_ge ((risk_bound G C y i d).trans_eq hz)

theorem small {Y : Type} [TopologicalSpace Y] {y : Y} {v : Y → Mix A s}
    (hv : Continuous v) (hx : v y ∈ rectangle M) {i : I} {d : A s i} (hd : d ∉ M i)
    {f : Y → ℝ} (hf : Continuous f) (hy : 0 ≤ f y) :
    Lower (𝓝 y) (fun z => hazard G C (v z)) (fun z => (v z i).mass d * f z) := by
  intro ε he
  have hr : Continuous (fun z => risk G C (v z) i d) :=
    (continuous_play_mean i (fun a => (G.move s a).mean (outside C)) d).comp hv
  have hlt : -ε * risk G C (v y) i d < f y :=
    (mul_neg_of_neg_of_pos (neg_neg_of_pos he) (W.exposed hx hd)).trans_le hy
  filter_upwards [isOpen_lt (continuous_const.mul hr) hf |>.mem_nhds hlt] with z hz
  calc
    _ ≤ -ε * ((v z i).mass d * risk G C (v z) i d) :=
      mul_le_mul_of_nonpos_left (risk_bound _ _ _ _ _) (neg_nonpos.mpr he.le)
    _ = (v z i).mass d * (-ε * risk G C (v z) i d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_lt hz) ((v z i).pos d)

#print axioms confined
#print axioms small
end Wall
end UE.Game.Saddle
