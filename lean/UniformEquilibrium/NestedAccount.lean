import UniformEquilibrium.NestedSeed
import UniformEquilibrium.NestedRatio

/-!
Bookkeeping for successively smaller classes. Each new face receives
a factor of r² relative to the preceding estimate. No rate of convergence
for the probabilities of individual exits is required.
-/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {κ r : ℝ}

/-- The two upper bounds on a recipient's contribution. On the first
class the two functions coincide. -/
structure Entry (S : Type) where
  scope : Finset S
  high : S → ℝ
  low : S → ℝ
  rank : ℕ

def Entry.Allows (E : Entry S) (p : Law S) (r v : ℝ) :=
  v ≤ p.mean E.high ∧ (p.mean (outside E.scope) ≤ r/2 → v ≤ p.mean E.low)

structure Account (I S : Type) where
  root : Finset S
  members : Finset I
  seed : I → ℝ
  record : I → Entry S
  depth : ℕ

namespace Account
variable (T : Account I S)

def extra (r : ℝ) (i : I) := (r^2) ^ (T.record i).rank.succ

def weight (r : ℝ) (i : I) := T.seed i + T.extra r i

def total (r : ℝ) (f : I → ℝ) := ∑ i ∈ T.members, T.weight r i * f i

def Allows (p : Law S) (r : ℝ) (f : I → ℝ) :=
  ∀ i ∈ T.members, (T.record i).Allows p r (f i)

def Low (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S)
    (r b : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x →
    ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
    (∀ i ∈ J, chance G T.root x i (a i) ≤ 2*r) →
    ∀ f, T.Allows (transition G (force x a J)) r f →
    T.total r f ≤ -(b * (r^2)^T.depth) * hazard G C (force x a J)

def Valid (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), T.Low G m η α C r b

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem extra_pos (hr : 0 < r) (i : I) : 0 < T.extra r i := by
  unfold extra
  positivity

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem extra_bound (hr : 0 < r) (hr' : r ≤ 1) (i : I) : T.extra r i ≤ r^2 := by
  rw [extra,pow_succ]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ hr.le hr'))

variable {T}
theorem Valid.weaken (h : T.Valid G m η w C) (le : α ≤ w) :
    T.Valid G m η α C := by
  obtain ⟨b,hb,low⟩ := h
  refine ⟨b,hb,low.mono fun r hr s hs x hx => hr s hs x ⟨hx.1,fun i d => ?_⟩⟩
  exact (hx.2 i d).trans (add_le_add_left (le i) _)

theorem Valid.neutral (h : T.Valid G m η w C)
    (hB : Bottom (G.Edge m w κ C) C B) (hη : η < κ) :
    T.Valid G m η w B := by
  obtain ⟨k,hk,hk'⟩ := bottom_ratio hB hη
  obtain ⟨b,hb,low⟩ := h
  refine ⟨b/k, div_pos hb hk, ?_⟩
  filter_upwards [low] with r hr
  intro s hs x hx z J stay small f hf
  have ha : G.Admits m w η C x := ⟨hx.1.mono hB.2.1,hx.2⟩
  refine (hr s (hB.2.1 hs) x ha z J (fun K hK => (stay K hK).mono hB.2.1)
    small f hf).trans ?_
  have step := mul_le_mul_of_nonneg_left (hk' s hs x ha z J stay)
    (show 0 ≤ b/k * (r^2)^T.depth by positivity)
  rw [← mul_assoc, mul_right_comm (b/k) _ k, div_mul_cancel₀ _ hk.ne'] at step
  simpa only [neg_mul, neg_le_neg_iff] using step

def initial (C : Finset S) (L : Finset I) (μ : I → ℝ) (d : I → S → ℝ) :
    Account I S where
  root := C
  members := L
  seed := μ
  record i := ⟨C,d i,d i,0⟩
  depth := 0

def extend (T : Account I S) (k : I) (U : Finset S) (d l : S → ℝ) : Account I S :=
  { T with
    members := insert k T.members
    record := Function.update T.record k ⟨U,d,l,T.depth⟩
    depth := T.depth.succ }

variable (T) {k : I} {U : Finset S} {d l : S → ℝ}

omit [Fintype I] [Fintype S] in
theorem extend_total (hk : k ∉ T.members) (hμ : T.seed k = 0)
    (r : ℝ) (f : I → ℝ) :
    (T.extend k U d l).total r f =
    (r^2)^T.depth.succ * f k + T.total r f := by
  simp only [total,extend,weight,extra,sum_insert hk,Function.update_self,hμ,zero_add]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]

omit [Fintype I] in
theorem extend_allows (hk : k ∉ T.members) {p : Law S} {f : I → ℝ}
    (h : (T.extend k U d l).Allows p r f) :
    T.Allows p r f ∧ (Entry.mk U d l T.depth).Allows p r (f k) := by
  constructor
  · intro i hi
    have e := h i (mem_insert_of_mem hi)
    simpa only [extend, Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))] using e
  simpa only [extend,Function.update_self] using h k (mem_insert_self _ _)

end Account
end UE.Game.Nested
