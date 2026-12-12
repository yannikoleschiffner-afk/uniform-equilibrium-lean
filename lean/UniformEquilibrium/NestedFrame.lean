import UniformEquilibrium.NestedContact

/-! A class before restoring communication. This intermediate form
is useful both after an activation and immediately above a birth. -/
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

namespace File
structure Frame (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ) (H : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop
    extends P.State D η U α H v g, P.Contacts D η V b U H where
  live : ∀ t ∈ H, ¬ G.Statewise t
  minima : ∀ t ∈ H, Minima (U t) α
  common : ∀ s ∈ H, ∀ t ∈ H, U s = U t
  shared : ∀ i, i ∉ P.plan.book.members → SharedContact D η c V H (P.pt i)
  gaps : P.Gaps G V b H g

theorem Present.frame (h : P.Present D η V b U α H v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) (hb : 0 < b) :
    ∃ a₀, P.Frame D η c V b U α H v a₀ := by
  obtain ⟨a,ha,le,gap⟩ := h.toState.gaps tu hb
  exact ⟨a,h.toState.relax ha le,h.toContacts,h.live,h.minima,h.common,h.contact land tu,gap⟩

namespace Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
include h red

theorem current' (k : I) (hk : k ∉ R.book.members) : P.scope k = H :=
  h.current k (fun hi => hk (red.extend hi))

theorem ray' (k : I) (hk : k ∉ R.book.members) : R.ray k = outside H := by
  rw [red.sameRay,h.ray,h.current' red k hk]

theorem owner' (k : I) (hk : k ∉ R.book.members) :
    Owner D η c V b C α R k (P.pt k) := by
  have hn : k ∉ P.plan.book.members := fun hi => hk (red.extend hi)
  refine ⟨(h.shared k hn).restrict red.subset,fun t ht => h.height k hn t (red.subset ht),
    h.above k,h.owner k,?_,fun t ht => h.facing k hn t (red.subset ht),?_,hk,red.sup,?_,red.active⟩
  · intro t ht i
    change D.m t i - η ≤ _
    linarith only [h.toState.bound t (red.subset ht) i]
  · intro t ht
    rw [red.row,red.seed,h.row k hn t (red.subset ht)]
  intro i hi t ht
  change D.m t i - η = _
  linarith only [red.tight i hi t ht]

def increments (C : Finset S) (α : I → ℝ) (d : I → S → I → ℝ) :=
  fun i => excess C α (d i) i

theorem original : R.rebase (increments C α (fun i t => if t ∈ H then P.pt i else P.label i t))
      (outside C) = R.rebase R.high (outside C) := by
  let d (i : I) (t : S) := if t ∈ H then P.pt i else P.label i t
  have he (i : I) (hi : i ∉ R.book.members) : increments C α d i = R.high i := by
    funext t
    rw [red.sameHigh,h.high,h.current' red i hi]
    by_cases ht : t ∈ H
    · simp [increments,excess,d,ht,h.owner]
    have hn : t ∉ C := fun hc => ht (red.subset hc)
    simp [increments,excess,d,ht,hn]
  have change (f : I → S → ℝ) :
      (fun i => if i ∈ R.book.members then f i else increments C α d i) =
      fun i => if i ∈ R.book.members then f i else R.high i := by
    funext i
    by_cases hi : i ∈ R.book.members <;> simp [hi,he]
  change R.rebase (increments C α d) _ = _
  unfold Scheme.rebase
  rw [change,change]

theorem motion (ok : ∀ i, D.Inputs η (d i))
    (le : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ H, G.live V t (d i t) ≤ b-g) :
    R.Motion G D.m η α H C g (increments C α d) (outside C) := by
  refine ⟨⟨Scheme.outside_antitone red.subset,le_rfl⟩,?_,?_,?_⟩
  · intro i hi t
    unfold increments excess
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht]
      exact sub_nonpos.mpr (h.toState.bound _ (red.subset ht) i)
    rw [ite_eq_right ht]
    linarith only [((ok i).box (h.shared i (fun h => hi (red.extend h))).land.small.1.le t i).1]
  · exact fun _ _ _ ht => ite_eq_left ht
  intro i hi s hs x hx a hz
  have own := h.owner' red i hi
  refine (own.estimate (ok i) hs hx hz).trans ?_
  exact SharedContact.exterior_gap _ red.subset (le i hi) (gap i hi)

theorem restore (ok : ∀ i, D.Inputs η (d i))
    (hp : 0 < a₀) (small : a₀ ≤ g)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b-a₀) :
    (R.rebase (increments C α d) (outside C)).Ready G D.m η α C a₀ := by
  have corr : (R.rebase (increments C α d) (outside C)).Correct D.m η α C := by
    refine Scheme.rebase_correct red.toCorrect
      ⟨Scheme.outside_antitone (red.subset.trans (red.root.symm ▸ h.root)),le_rfl⟩ ?_
      (fun _ _ _ ht => ite_eq_left ht)
    intro i hi t
    unfold increments excess
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht]
      exact sub_nonpos.mpr (h.toState.bound _ (red.subset ht) i)
    rw [ite_eq_right ht]
    linarith only [((ok i).box (h.shared i (fun h => hi (red.extend h))).land.small.1.le t i).1]
  refine ⟨corr,red.sup,red.valid,?_,hp⟩
  intro i
  by_cases hi : i ∈ R.book.members
  · exact Scheme.rebase_rate ((red.rates i).relax small red.toCorrect) red.sup hi
  intro s hs x hx a hz
  let S' := R.rebase (increments C α d) (outside C)
  have he : S'.ray i = outside C := ite_eq_right hi
  have hhi : S'.high i = increments C α d i := ite_eq_right hi
  change (G.response x i a).mean (S'.high i) = 0 at hz
  rw [hhi] at hz
  change (∑ j, S'.row i j * S'.pay i (G.response x i a) j) ≤ -a₀ * (G.response x i a).mean (S'.ray i)
  rw [he,← (show S'.Supported from red.sup).sum,Scheme.value S' i _ hi]
  unfold S'
  rw [Scheme.rebase_value]
  exact ((h.owner' red i hi).estimate (ok i) hs hx hz).trans
    (SharedContact.direct_gap _ (gap i hi))

#print axioms motion
#print axioms restore
end Frame
end File
end UE.Game.Nested
