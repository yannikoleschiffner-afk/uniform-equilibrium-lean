import UniformEquilibrium.NestedRebase

/-! Continuation of the free-owner scores after a block of contractions.
First move the hazards. Then move all exterior labels. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}
variable {H : Finset S} {d : I → S → ℝ} {e : S → ℝ}

variable {Y : Type} [MetricSpace Y] {v : Y → I → S → ℝ} {a' : Y → S → ℝ}

omit [Fintype I] [Fintype S] in
theorem rebase_family (L : Scheme I S)
    (cv : ∀ i t, Continuous fun y => v y i t) (ca : ∀ t, Continuous fun y => a' y t) :
    Family (fun y => L.rebase (v y) (a' y)) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),
    ?_,?_,?_,fun i j => continuous_const (y := L.row i j)⟩
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simp only [rebase,hi,↓reduceIte]
      exact continuous_const
    simpa only [rebase,hi,↓reduceIte] using cv i t
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simp only [rebase,hi,↓reduceIte]
      exact continuous_const
    simpa only [rebase,hi,↓reduceIte] using cv i t
  intro i t
  by_cases hi : i ∈ L.book.members
  · simp only [rebase,hi,↓reduceIte]
    exact continuous_const
  simpa only [rebase,hi,↓reduceIte] using ca t

theorem Link.move [PreconnectedSpace Y] [∀ s i, Nonempty (A s i)]
    (h : L.Link G D.m η α H C g) (sub : H ⊆ L.book.root)
    (cv : ∀ i t, Continuous fun y => v y i t) (ca : ∀ t, Continuous fun y => a' y t)
    (ok : ∀ y, L.Motion G D.m η α H C g (v y) (a' y)) (hs : s ∈ C)
    (p q : Y) (hp : (L.rebase (v p) (a' p)).Carries G C s n) :
    (L.rebase (v q) (a' q)).Carries G C s n := by
  obtain ⟨M,hM,bd⟩ := L.bounded
  refine Scheme.move (β := fun _ => α) (rebase_family L cv ca)
    (fun y => h.correct sub (ok y)) hs ?_ p q hp
  filter_upwards [common_tests h.valid h.gap hM] with r hr
  intro hp y
  exact hr hp (L.rebase (v y) (a' y)) rfl α le_rfl (h.correct sub (ok y)) (h.high sub (ok y) hM bd) _ hs

theorem Link.origin (h : L.Link G m η α H C g)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = outside H)
    (he : outside H ≤ e ∧ e ≤ outside C) :
    L.Motion G m η α H C g L.high e := by
  refine ⟨he,fun i _ t => (h.floor i t).1.trans (h.floor i t).2,
    fun i _ t ht => (h.vanish i t ht).2.1,?_⟩
  intro i hi s hs x hx a hz
  have loss := h.rates i _ hs _ hx a hz
  rw [← h.sup.sum, value L i _ hi,ray i hi] at loss
  exact loss

omit [Fintype I] [Fintype S] in
theorem same_rebase (low : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = e) : L.rebase L.high e = L := by
  have a : (fun i => if i ∈ L.book.members then L.low i else L.high i) = L.low := by
    funext i
    by_cases hi : i ∈ L.book.members
    · exact ite_eq_left hi
    rw [ite_eq_right hi,low i hi]
  have b : (fun i => if i ∈ L.book.members then L.ray i else e) = L.ray := by
    funext i
    by_cases hi : i ∈ L.book.members
    · exact ite_eq_left hi
    rw [ite_eq_right hi,ray i hi]
  simp only [rebase,a,b,ite_self]

theorem Link.change_hazard [∀ s i, Nonempty (A s i)]
    (h : L.Link G D.m η α H C g) (sub : H ⊆ L.book.root)
    (low : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = outside H)
    (hs : s ∈ C) (carry : L.Carries G C s n) :
    (L.rebase L.high (outside C)).Carries G C s n := by
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f := segment (outside H) (outside C)
  have hc (t : S) : Continuous (fun z => f z t) :=
    cont_interp continuous_subtypeVal continuous_const continuous_const
  have ok (z : Segment) : L.Motion G D.m η α H C g L.high (f z) :=
    h.origin ray ⟨fun t => le_interp z.property le_rfl (outside_antitone h.subset t),
      fun t => interp_le z.property (outside_antitone h.subset t) le_rfl⟩
  have step := h.move (v := fun _ => L.high) sub (fun _ _ => continuous_const) hc ok hs
    startPoint endPoint (n := n)
  have h0 : f startPoint = outside H := segment_zero _ _
  have h1 : f endPoint = outside C := segment_one _ _
  rw [h0,h1,same_rebase low ray] at step
  exact step carry

#print axioms Link.change_hazard
end Scheme
end UE.Game.Nested
