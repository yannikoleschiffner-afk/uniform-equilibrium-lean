import UniformEquilibrium.NestedFamily

/-! A quantitative loss per unit of contact hazard supplies the
large-hazard test, including under changes to a free recipient. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

def Rate (L : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (k : I) (g : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ d,
    (G.response x k d).mean (L.high k) = 0 →
    ∑ i, L.row k i * L.pay k (G.response x k d) i ≤ -g * (G.response x k d).mean (L.ray k)

def Rates (L : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (g : ℝ) : Prop := ∀ k, L.Rate G m η α C k g

def Supported (L : Scheme I S) : Prop :=
  ∀ i, i ∉ L.book.members → ∀ k, L.row k i = 0

def Bounded (L : Scheme I S) (M : ℝ) : Prop := ∀ i t, L.high i t ≤ M

omit [DecidableEq I] in
theorem bounded (L : Scheme I S) : ∃ M, 0 ≤ M ∧ L.Bounded M := by
  have large : ∀ᶠ M : ℝ in atTop, ∀ i t, L.high i t ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  exact ((eventually_ge_atTop 0).and large).exists

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem Supported.inactive (h : L.Supported) (hi : k ∉ L.book.members) :
    L.book.seed k = 0 := (L.diagonal k).symm.trans (h _ hi k)

omit [DecidableEq I] [Fintype S] in
theorem Supported.sum (h : L.Supported) (k : I) (f : I → ℝ) :
    ∑ i ∈ L.book.members, L.row k i * f i = ∑ i, L.row k i * f i :=
  sum_subset (subset_univ _) fun i _ hi => by rw [h i hi k,zero_mul]

omit [Fintype I] in
theorem Correct.bound (h : L.Correct m η α C) (hm : L.Bounded M)
    (k : I) (p : Law S) (i : I) : L.pay k p i ≤ M := by
  apply le_trans _ (p.const M).le
  apply Law.mono
  intro t
  by_cases hi : i = k
  · subst i
    simpa only [changed,Function.update_self] using hm k t
  rw [changed,Function.update_of_ne hi]
  exact (h.floor i t).2.trans (hm i t)

theorem Rates.high (h : L.Rates G m η α C g)
    (ok : L.Correct m η α C) (sup : L.Supported) (hm : L.Bounded M) :
    L.High G m η α C g M := by
  intro s hs x hx k d hp he
  refine standard hp ?_ (fun i _ => ok.bound hm k _ i)
  rw [sup.sum]
  exact h k s hs x hx d he

theorem Rate.mono (h : L.Rate G m η α C k g) (sub : B ⊆ C)
    (ha : w ≤ α) : L.Rate G m η w B k g :=
  fun _ hs x hx => h _ (sub hs) x ⟨hx.1.mono sub,
    fun j d => (hx.2 j d).trans (add_le_add_left (ha j) _)⟩

theorem Rate.transfer (h : L.Rate G m η α C k g)
    (row : R.row k = L.row k) (ray : R.ray k = L.ray k) (hi : R.high k = L.high k)
    (lo : ∀ i, i ≠ k → L.row k i ≠ 0 → R.low i ≤ L.low i) :
    R.Rate G m η α C k g := by
  intro s hs x hx d he
  rw [hi] at he
  rw [row,ray]
  refine le_trans ?_ (h _ hs x hx d he)
  refine sum_le_sum fun i _ => ?_
  by_cases hn : L.row k i = 0
  · simp [hn]
  refine mul_le_mul_of_nonneg_left (Law.mono _ ?_) (L.row_nonneg k i)
  intro t
  by_cases hk : i = k
  · subst i
    simp [changed,hi]
  simp only [changed,Function.update_of_ne hk]
  exact lo i hk hn t

structure Ready (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (C : Finset S) (g : ℝ) : Prop extends L.Correct m η α C where
  sup : L.Supported
  valid : L.book.Valid G m η α C
  rates : L.Rates G m η α C g
  gap : 0 < g

theorem Ready.passes (h : L.Ready G m η α C g) (hs : s ∈ C) : L.Passes G C s := by
  obtain ⟨M,hM,bd⟩ := L.bounded
  exact (tested h.toCorrect h.valid (h.rates.high h.toCorrect h.sup bd) h.gap hM).mono
    fun _ h' hr => h' hr s hs

#print axioms Ready.passes
end Scheme
end UE.Game.Nested
