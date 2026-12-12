import UniformEquilibrium.DiscountedProduct

/-! Best-response inequalities for arbitrary real scores. The scores
can use perceived opponents different from the actual marginals. -/
noncomputable section
namespace UE.Index
open Finset Topology Discounted

variable {T : Type} [Fintype T]

theorem mass_injective : Function.Injective (Law.mass (T := T)) := by
  rintro ⟨p, hp, sp⟩ ⟨q, hq, sq⟩ e
  change p = q at e
  subst q
  rfl

scoped instance : T2Space (Law T) :=
  (show IsEmbedding (Law.mass (T := T)) from ⟨⟨rfl⟩, mass_injective⟩).t2Space

def Best (p : Law T) (f : T → ℝ) : Prop :=
  ∀ d, 0 < p.mass d → ∀ b, f b ≤ f d

theorem best_iff (p : Law T) (f : T → ℝ) :
    Best p f ↔ ∀ d, f d ≤ p.mean f := by
  constructor
  · intro h d
    refine (p.const (f d)).symm.le.trans (sum_le_sum fun b _ => ?_)
    rcases (p.pos b).eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (h b hp d) hp.le
  · intro h d hp b
    have nonneg (a : T) : 0 ≤ p.mass a * (p.mean f - f a) :=
      mul_nonneg (p.pos a) (sub_nonneg.mpr (h a))
    have hz : (∑ a, p.mass a * (p.mean f - f a)) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul, Law.mean, sub_self]
    have hd := (single_le_sum (fun a _ => nonneg a) (mem_univ d)).trans_eq hz
    exact (h b).trans (sub_nonpos.mp (nonpos_of_mul_nonpos_right hd hp))

variable {I S : Type} (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Score (s : S) := Mix A s → ∀ i, A s i → ℝ

variable {A} {s : S}

def eqSet (g : Score A s) : Set (Mix A s) :=
  {x | ∀ i, Best (x i) (g x i)}

theorem mem_eqSet (g : Score A s) (x : Mix A s) :
    x ∈ eqSet g ↔ ∀ i d, 0 < (x i).mass d → ∀ b, g x i b ≤ g x i d := Iff.rfl

theorem eqSet_iff (g : Score A s) (x : Mix A s) :
    x ∈ eqSet g ↔ ∀ i d, g x i d ≤ (x i).mean (g x i) :=
  forall_congr' fun i => best_iff (x i) (g x i)

/-- Selection of a relatively open and closed part of the equilibrium set. -/
def Isolated (g : Score A s) (T : Set (Mix A s)) : Prop :=
  T ⊆ eqSet g ∧ IsClosed T ∧ IsClosed (eqSet g \ T)

#print axioms eqSet_iff
end UE.Index
