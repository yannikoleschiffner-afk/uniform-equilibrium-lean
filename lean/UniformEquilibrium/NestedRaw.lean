import UniformEquilibrium.NestedScheme

/-!
For a change whose contact hazard e is large, y measures escape
from the older class. Normally y = e. During a contraction y can
vanish, in which case at least one recipient has a strict loss.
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

variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

namespace Scheme
variable (L : Scheme I S)

def changed (k : I) := Function.update L.low k (L.high k)

def pay (k : I) (p : Law S) (i : I) := p.mean (L.changed k i)

def Pressure (k : I) (p : Law S) (g M : ℝ) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧
    (∑ i ∈ L.book.members, L.row k i * L.pay k p i) ≤ -g*y ∧
    (∀ i ∈ L.book.members, p.mean (L.ray k) * L.pay k p i ≤ M*y) ∧
    (0 < y ∨ ∃ i ∈ L.book.members, L.pay k p i < 0)

def High (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (g M : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ k d,
    0 < (G.response x k d).mean (L.ray k) → (G.response x k d).mean (L.high k) = 0 →
    L.Pressure k (G.response x k d) g M

def Large (r g M : ℝ) := 0 < r ∧ r ≤ 1 ∧ (L.book.members.card:ℝ) * r * M < g

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem large (hg : 0 < g) (M : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ), L.Large r g M := by
  have hc : Continuous (fun r : ℝ => (L.book.members.card:ℝ)*r*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (L.book.members.card:ℝ)*r*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds hg)] with r hr h1 h2
  exact ⟨hr,h1,h2⟩

variable {L} {p : Law S}

omit [Fintype I] in
theorem Pressure.strict (h : L.Pressure k p g M) (hM : 0 ≤ M) (hr : L.Large r g M)
    (he : r ≤ p.mean (L.ray k)) :
    ∑ i ∈ L.book.members, L.price r k i * L.pay k p i < 0 := by
  obtain ⟨y,hy,loss,hcost,any⟩ := h
  have po := hr.1
  have bound (i : I) (hi : i ∈ L.book.members) : L.pay k p i ≤ M*y/r := by
    rw [le_div_iff₀ po, mul_comm]
    rcases le_total (L.pay k p i) 0 with hn | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos po.le hn).trans (mul_nonneg hM hy)
    exact (mul_le_mul_of_nonneg_right he hp).trans (hcost i hi)
  simp only [price,add_mul,sum_add_distrib]
  rcases any with pos | ⟨i,hi,hneg⟩
  · have upper := L.book.extra_total po hr.2.1 (div_nonneg (mul_nonneg hM hy) po.le) bound
    have eq : L.book.members.card * r^2 * (M*y/r) =
        L.book.members.card * r * M * y := by field_simp
    rw [eq] at upper
    linarith only [upper,loss,mul_lt_mul_of_pos_right hr.2.2 pos]
  · by_cases py : 0 < y
    · have upper := L.book.extra_total po hr.2.1 (div_nonneg (mul_nonneg hM hy) po.le) bound
      have eq : L.book.members.card * r^2 * (M*y/r) =
          L.book.members.card * r * M * y := by field_simp
      rw [eq] at upper
      linarith only [upper,loss,mul_lt_mul_of_pos_right hr.2.2 py]
    have ey := hy.antisymm (le_of_not_gt py)
    rw [← ey,mul_zero] at loss
    refine add_neg_of_nonpos_of_neg loss (sum_neg' ?_ ⟨i,hi,?_⟩)
    · intro j hj
      have hn := bound j hj
      rw [← ey,mul_zero,zero_div] at hn
      exact mul_nonpos_of_nonneg_of_nonpos (L.book.extra_pos po j).le hn
    exact mul_neg_of_pos_of_neg (L.book.extra_pos po i) hneg

omit [Fintype I] in
theorem standard (he : 0 < p.mean (L.ray k))
    (loss : (∑ i ∈ L.book.members, L.row k i * L.pay k p i) ≤ -g*p.mean (L.ray k))
    (upper : ∀ i ∈ L.book.members, L.pay k p i ≤ M) : L.Pressure k p g M :=
  ⟨_,he.le,loss,fun i hi =>
    (mul_le_mul_of_nonneg_left (upper i hi) he.le).trans_eq (mul_comm _ _),Or.inl he⟩

#print axioms Pressure.strict
end Scheme
end UE.Game.Nested
