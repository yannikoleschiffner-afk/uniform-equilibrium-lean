import UniformEquilibrium.NestedRates
import UniformEquilibrium.NestedNearby
import UniformEquilibrium.NestedRecord

/-! Any two permitted owner rows at the same minimum give the same
index. The loss estimate is linear in the row, while its hypothesis
only uses the high increment. -/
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
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}

namespace Scheme

def blend (L R : Scheme I S) (eq : L.book = R.book) (t : Set.Icc (0:ℝ) 1) : Scheme I S :=
  { L with
    row := fun k i => interp t.val (L.row k i) (R.row k i)
    row_nonneg := fun k i => le_interp t.property (L.row_nonneg k i) (R.row_nonneg k i)
    diagonal := fun i => by rw [L.diagonal,R.diagonal,eq,interp_self] }

omit [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem blend_family (eq : L.book = R.book) : Family (blend L R eq) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp only [blend]; exact continuous_const,
    fun _ _ => by simp only [blend]; exact continuous_const,fun _ _ => by simp only [blend]; exact continuous_const,fun _ _ => by simp only [blend]; exact continuous_const,?_⟩
  intro k i
  simp only [blend,interp]
  fun_prop

theorem same_rows (h : L.Ready G D.m η α C g) (h' : R.Ready G D.m η α C g)
    (eq : L.book = R.book) (lo : L.low = R.low) (hi : L.high = R.high) (ray : L.ray = R.ray)
    (hs : s ∈ C) (hc : L.Carries G C s n) : R.Carries G C s n := by
  let _ : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have sup (t : Set.Icc (0:ℝ) 1) : (blend L R eq t).Supported := by
    intro i hn k
    change i ∉ L.book.members at hn
    simp only [blend,h.sup i hn k,h'.sup i (eq ▸ hn) k,interp_self]
  have rates (t : Set.Icc (0:ℝ) 1) : (blend L R eq t).Rates G D.m η α C g := by
    intro k s hs x hx d hz
    let p := G.response x k d
    have hz' : p.mean (R.high k) = 0 := by rw [← hi]; exact hz
    have hr := h'.rates k s hs x hx d hz'
    have hp : L.pay k p = R.pay k p := by
      funext i
      unfold pay changed
      rw [lo,hi]
    change (∑ i, R.row k i * R.pay k p i) ≤ -g * p.mean (R.ray k) at hr
    rw [← ray,← hp] at hr
    refine le_trans ?_ (interp_le t.property (h.rates k s hs x hx d hz) hr)
    change (∑ i, interp t.val (L.row k i) (R.row k i) * L.pay k p i) ≤ _
    simp only [interp,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact le_rfl
  have zero : blend L R eq 0 = L := by
    simp only [blend,Set.Icc.coe_zero,interp_zero]
  have one : blend L R eq 1 = R := by
    simp only [blend,Set.Icc.coe_one,interp_one]
    congr
  rw [← one]
  obtain ⟨M,hM,bd⟩ := L.bounded
  have ok (t : Set.Icc (0:ℝ) 1) : (blend L R eq t).Correct D.m η α C :=
    ⟨h.tight,h.vanish,h.ray,h.floor,h.limits⟩
  refine move (F := blend L R eq) (β := fun _ => α) (blend_family eq)
    ok hs ?_ 0 1 (by rwa [zero])
  filter_upwards [common_tests h.valid h.gap hM] with r tests hr t
  exact tests hr (blend L R eq t) rfl _ le_rfl (ok t) ((rates t).high (ok t) (sup t) bd) s hs

#print axioms same_rows
end Scheme
end UE.Game.Nested
