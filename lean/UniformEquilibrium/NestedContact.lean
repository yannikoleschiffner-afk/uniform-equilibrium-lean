import UniformEquilibrium.NestedRecord

/-! Recover the quantitative estimate for a free owner directly
from the derivative at the coordinate minimum. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}

variable {P : File I S} {k : I} {d : A s k} {a₀ : ℝ} {M : ℝ}

def excess (C : Finset S) (α : I → ℝ) (u : S → I → ℝ) (k : I) (t : S) : ℝ :=
  if t ∈ C then 0 else u t k - α k

omit [∀ s i, Nonempty (A s i)] in
theorem Scheme.Rate.relax (h : L.Rate G D.m η α C k g) (le : a₀ ≤ g)
    (ok : L.Correct D.m η α C) : L.Rate G D.m η α C k a₀ := by
  intro s hs x hx d hz
  have hn : 0 ≤ (G.response x k d).mean (L.ray k) := Law.nonneg _ fun t =>
    le_trans (by unfold outside; split <;> norm_num) (ok.ray k t).1
  exact (h s hs x hx d hz).trans (mul_le_mul_of_nonneg_right (neg_le_neg le) hn)

theorem Scheme.Ready.relax (h : L.Ready G D.m η α C g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : L.Ready G D.m η α C a₀ :=
  { h with rates := fun k => (h.rates k).relax le h.toCorrect, gap := hp }

theorem File.State.relax (h : P.State D η U α C v g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : P.State D η U α C v a₀ :=
  { h with ready := h.ready.relax hp le }

theorem File.Present.relax (h : P.Present D η V b U α C v g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : P.Present D η V b U α C v a₀ :=
  { h with ready := h.ready.relax hp le }

omit [∀ s i, Nonempty (A s i)] in
theorem exterior_height (tu : D.Tuple η V b U) (hb : 0 < b)
    (ext : Guardian.Exterior D η U C u) (t : S) (ht : t ∉ C) :
    G.live V t (u t) < b := by
  by_cases hs : G.Statewise t
  · simpa only [live,hs,↓reduceIte] using hb
  exact (ite_eq_right hs : G.live V t (u t) = _).trans_lt
    (part_subset ((tu t).2 hs) ((ext t ht).2 hs).1).2

def File.Gaps (P : File I S) (G : Game A) (V : S → (I → ℝ) → ℝ) (b : ℝ) (C : Finset S)
    (g : ℝ) : Prop :=
  ∀ i, i ∉ P.plan.book.members → ∀ t ∉ C, G.live V t (P.label i t) ≤ b - g

theorem File.State.gaps (h : P.State D η U α C v g) (tu : D.Tuple η V b U) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a ≤ g ∧ P.Gaps G V b C a := by
  have ev : ∀ᶠ r in 𝓝 (0:ℝ), P.Gaps G V b C r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    have hlt := exterior_height tu hb (h.ext i) t (by rwa [h.current i hi])
    filter_upwards [eventually_lt_nhds (sub_pos.mpr hlt)] with r hr
    linarith only [hr]
  have ok : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ g ∧ P.Gaps G V b C r :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((ev.and (ge_mem_nhds h.ready.gap)).mono (fun _ h => h.symm) |>.filter_mono nhdsWithin_le_nhds)
  exact ok.exists

structure Owner (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (C : Finset S) (α : I → ℝ) (L : Scheme I S) (k : I) (w : I → ℝ) : Prop where
  common : SharedContact D η c V C w
  height : ∀ t ∈ C, V t w = b
  covers : α ≤ w
  at_floor : w k = α k
  lower : ∀ t ∈ C, D.lo η t ≤ α
  facing : ∀ t ∈ C, Facing (V t) (D.lo η t) (G.high t) k w
  row : ∀ t ∈ C, L.row k = weights (V t) w k L.book.seed
  free : k ∉ L.book.members
  supp : L.Supported
  tight : ∀ i ∈ L.book.members, ∀ t ∈ C, D.lo η t i = α i
  increment : ∀ i ∈ L.book.members, L.low i = Scheme.delta D.m η α i

namespace Owner
variable (h : Owner D η c V b C α L k w)
include h
omit [∀ s i, Nonempty (A s i)] in
theorem estimate (hu : D.Inputs η u) (hs : s ∈ C)
    (safe : G.Admits D.m α η C x)
    (hz : (G.response x k d).mean (excess C α u k) = 0) :
    L.rawValue k (G.response x k d) ≤ (G.response x k d).mean (fun t =>
      if t ∈ C then 0 else G.live V t (u t) - b) := by
  let f := Function.update L.low k (excess C α u k)
  have he : f k = excess C α u k := Function.update_self _ _ _
  have mem (i : I) (hm : weights (V s) w k L.book.seed i ≠ 0) : i ∈ L.book.members := by
    rw [← h.row s hs] at hm
    exact by_contra fun hn => hm (h.supp i hn k)
  have eq (i : I) (hi : i ∈ L.book.members) : f i = L.low i :=
    Function.update_of_ne (show i ≠ k from fun e => h.free (e ▸ hi)) _ _
  have val : L.rawValue k (G.response x k d) =
      ∑ i, weights (V s) w k L.book.seed i * (G.response x k d).mean (f i) := by
    rw [← h.row s hs,← h.supp.sum]
    exact sum_congr rfl fun i hi => by rw [eq i hi]
  rw [val,← h.height s hs]
  refine h.common.owner_raw hs hu h.covers (h.lower s hs) (h.facing s hs) h.at_floor
    he ?_ ?_ safe (he ▸ hz)
  · intro i _ hi t ht
    rw [eq i (mem i hi),h.increment i (mem i hi)]
    exact sub_eq_zero.mpr (h.tight i (mem i hi) t ht)
  intro i _ hi t _
  rw [eq i (mem i hi),h.increment i (mem i hi)]
  exact sub_le_sub_right ((hu.box h.common.land.small.1.le t i).1) _
end Owner

#print axioms Owner.estimate
end UE.Game.Nested
