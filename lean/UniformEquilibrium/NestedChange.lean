import UniformEquilibrium.NestedRates
import UniformEquilibrium.NestedNearby

/-! Changing the small-hazard score of an inactive coordinate. Every
old recipient keeps its coefficients throughout the interpolation. -/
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

variable {l : S → ℝ} {Y : Type} [MetricSpace Y] {F : Y → Scheme I S}

theorem Ready.move [∀ s i, Nonempty (A s i)] [PreconnectedSpace Y]
    (h : Family F) (hs : s ∈ C)
    (same : ∀ p q, (F p).book = (F q).book)
    (ok : ∀ p, (F p).Ready G D.m η α C g)
    (high : ∀ p q, (F p).high = (F q).high)
    (p q : Y) (hp : (F p).Carries G C s n) : (F q).Carries G C s n := by
  obtain ⟨M,hM,bd⟩ := (F p).bounded
  have bound (y : Y) : (F y).Bounded M := by
    intro i t
    rw [high y p]
    exact bd i t
  refine Scheme.move (β := fun _ => α) h (fun v => (ok v).toCorrect) hs ?_ p q hp
  filter_upwards [common_tests (ok p).valid (ok p).gap hM] with r hr
  exact fun hp y => hr hp (F y) (same y p) α le_rfl (ok y).toCorrect
    ((ok y).rates.high (ok y).toCorrect (ok y).sup (bound y)) s hs

def replace (L : Scheme I S) (k : I) (l : S → ℝ) : Scheme I S :=
  { L with low := Function.update L.low k l }

omit [Fintype I] [Fintype S] in
theorem Correct.replace (h : L.Correct m η α C) (hk : k ∉ L.book.members)
    (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t) :
    (L.replace k l).Correct m η α C := by
  refine ⟨h.tight,?_,h.ray,?_,?_⟩
  · intro i t ht
    refine ⟨?_,(h.vanish i t ht).2⟩
    by_cases he : i = k
    · subst i
      simpa only [Scheme.replace,Function.update_self] using hz t ht
    simpa only [Scheme.replace,Function.update_of_ne he] using (h.vanish i t ht).1
  · intro i t
    by_cases he : i = k
    · subst i
      simpa only [Scheme.replace,Function.update_self] using hb t
    simpa only [Scheme.replace,Function.update_of_ne he] using h.floor i t
  intro i hi t
  have he : i ≠ k := fun he => hk (he ▸ hi)
  simpa only [Scheme.replace,Function.update_of_ne he] using h.limits i hi t

theorem Rates.replace (h : L.Rates G m η α C g) (sup : L.Supported)
    (hk : k ∉ L.book.members) (l : S → ℝ) :
    (L.replace k l).Rates G m η α C g := by
  intro i
  refine (h i).transfer rfl rfl rfl ?_
  intro j _ hj
  have ne : j ≠ k := by rintro rfl; exact hj (sup _ hk i)
  simp [Scheme.replace,ne]

theorem Ready.replace (h : L.Ready G m η α C g) (hk : k ∉ L.book.members)
    (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t) :
    (L.replace k l).Ready G m η α C g :=
  ⟨h.toCorrect.replace hk hz hb,h.sup,h.valid,h.rates.replace h.sup hk l,h.gap⟩

abbrev Segment := Set.Icc (0:ℝ) 1
def segment (f l : S → ℝ) (z : Segment) (t : S) := interp z (f t) (l t)

omit [Fintype S] in
theorem segment_zero (f l : S → ℝ) : segment f l ⟨0,le_rfl,zero_le_one⟩ = f :=
  funext fun _ => interp_zero _ _
omit [Fintype S] in
theorem segment_one (f l : S → ℝ) : segment f l ⟨1,zero_le_one,le_rfl⟩ = l :=
  funext fun _ => interp_one _ _

omit [Fintype I] [Fintype S] in
theorem replace_family (L : Scheme I S) (k : I) (l : S → ℝ) :
    Family (fun z : Segment => L.replace k (segment (L.low k) l z)) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),?_,
    fun i t => continuous_const (y := L.high i t),fun i t => continuous_const (y := L.ray i t),
    fun i j => continuous_const (y := L.row i j)⟩
  intro i t
  by_cases he : i = k
  · subst i
    simp only [replace,Function.update_self,segment]
    exact cont_interp continuous_subtypeVal continuous_const continuous_const
  simp only [replace,Function.update_of_ne he]
  exact continuous_const

theorem Ready.prepare [∀ s i, Nonempty (A s i)] (h : L.Ready G D.m η α C g)
    (hk : k ∉ L.book.members) (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, D.m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t)
    (hs : s ∈ C) (carry : L.Carries G C s n) :
    (L.replace k l).Carries G C s n := by
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ok (z : Segment) :
      (L.replace k (segment (L.low k) l z)).Ready G D.m η α C g := by
    refine h.replace hk ?_ ?_
    · intro t ht
      rw [segment,(h.vanish k t ht).1,hz t ht,interp_self]
    intro t
    exact ⟨le_interp z.property (h.floor k t).1 (hb t).1,
      interp_le z.property (h.floor k t).2 (hb t).2⟩
  have he : L.replace k (L.low k) = L := by simp [Scheme.replace]
  have step := Ready.move (replace_family L k l) hs (fun _ _ => rfl) ok (fun _ _ => rfl)
    ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩ (n := n)
  rw [segment_zero,he,segment_one] at step
  exact step carry

#print axioms Ready.prepare
end Scheme
end UE.Game.Nested
