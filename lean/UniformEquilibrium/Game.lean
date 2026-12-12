import UniformEquilibrium.BasicImports

/-! A public history stores completed stages, most recent first. At a new
stage the current public state is supplied separately. A strategy may be
specified arbitrarily on impossible histories. -/
noncomputable section
open Finset
namespace UE

structure Law (T : Type) [Fintype T] where
  mass : T → ℝ
  pos : ∀ t, 0 ≤ mass t
  total : ∑ t, mass t = 1

variable {T : Type} [Fintype T]

def Law.mean (p : Law T) (f : T → ℝ) : ℝ := ∑ t, p.mass t * f t

theorem Law.bound (p : Law T) {f : T → ℝ} {B : ℝ} (h : ∀ t, |f t| ≤ B) :
    |p.mean f| ≤ B := by
  calc
    _ ≤ ∑ t, |p.mass t * f t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, p.mass t * B := sum_le_sum fun t _ => by
      rw [abs_mul, abs_of_nonneg (p.pos t)]
      exact mul_le_mul_of_nonneg_left (h t) (p.pos t)
    _ = _ := by rw [← sum_mul, p.total, one_mul]

theorem Law.const (p : Law T) (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Joint (s : S) := ∀ i, A s i
abbrev History := List (Σ s, Joint A s)
abbrev Strategy (i : I) := History A → (s : S) → Law (A s i)
abbrev Profile := ∀ i, Strategy A i

/-- Rewards are conditional expectations given the public state and action.
The bound is part of the input and may be arbitrarily large. -/
structure Game where
  move : ∀ s, Joint A s → Law S
  reward : ∀ s, Joint A s → I → ℝ
  B : ℝ
  nonneg : 0 ≤ B
  bounded : ∀ s a i, |reward s a i| ≤ B

variable {A}

/-- Only one player's behavior is allowed to change. -/
def Deviation (σ τ : Profile A) (i : I) : Prop := ∀ j, j ≠ i → τ j = σ j

/-- Independent draws conditional on the public history. -/
def productLaw (σ : Profile A) (h : History A) (s : S) : Law (Joint A s) where
  mass a := ∏ i, (σ i h s).mass (a i)
  pos a := prod_nonneg fun i _ => (σ i h s).pos (a i)
  total := by
    rw [← Fintype.prod_sum (fun i => (σ i h s).mass)]
    simp only [Law.total, prod_const_one]

namespace Game
variable (G : Game A)

/-- Expected reward at date t, starting at history h and state s. Time starts at zero. -/
def stage (σ : Profile A) (i : I) : ℕ → History A → S → ℝ
  | 0, h, s => (productLaw σ h s).mean fun a => G.reward s a i
  | n+1, h, s => (productLaw σ h s).mean fun a =>
      (G.move s a).mean fun s' => stage σ i n (⟨s,a⟩ :: h) s'

theorem stage_bound (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) :
    |G.stage σ i t h s| ≤ G.B := by
  induction t generalizing h s with
  | zero =>
    rw [stage]
    exact Law.bound _ fun a => G.bounded s a i
  | succ n ih =>
    rw [stage]
    exact Law.bound _ fun a => Law.bound _ fun u => ih _ u

def stream (s : S) (σ : Profile A) (i : I) (t : ℕ) := G.stage σ i t [] s

theorem stream_bound (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    |G.stream s σ i t| ≤ G.B := G.stage_bound σ i t [] s

theorem stage_const {i : I} {c : ℝ} (hc : ∀ s a, G.reward s a i = c)
    (σ : Profile A) (t : ℕ) (h : History A) (s : S) : G.stage σ i t h s = c := by
  induction t generalizing h s with
  | zero => simp only [stage, hc, Law.const]
  | succ n ih => simp only [stage, ih, Law.const]

#print axioms stream_bound
end Game
end UE
