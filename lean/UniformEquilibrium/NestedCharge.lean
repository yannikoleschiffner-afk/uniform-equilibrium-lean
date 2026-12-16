import UniformEquilibrium.NestedActivate

/-! A common cutoff works even as the last activating coefficient
tends to zero. The actual strict loss can tend to zero with it. -/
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

def startPoint : Segment := ⟨0,le_rfl,zero_le_one⟩
def endPoint : Segment := ⟨1,zero_le_one,le_rfl⟩

theorem segment_positive {v : Segment} (h : v ≠ startPoint) : 0 < (v:ℝ) :=
  v.property.1.lt_of_ne (fun he => h (Subtype.ext he.symm))

theorem end_ne : endPoint ≠ startPoint :=
  fun h => one_ne_zero (congrArg Subtype.val h : (1:ℝ) = 0)

namespace Cut
variable (h : L.Cut G m η α C B g k)
include h

theorem gap_at : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ C, t ∉ B → delta m η α k t ≤ -d := by
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ C, t ∉ B → delta m η α k t ≤ -d := by
    refine eventually_all.mpr fun t => ?_
    by_cases hm : t ∈ C ∧ t ∉ B
    · have hp := neg_pos.mpr (h.negative t hm.1 hm.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)] with d hd
      change d ≤ -delta m η α k t at hd
      exact fun _ _ => by linarith
    exact Eventually.of_forall fun _ h1 h2 => (hm ⟨h1,h2⟩).elim
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and ha).exists

theorem pricing :
    ∃ M d : ℝ, 0 ≤ M ∧ 0 < d ∧ ∀ z : Segment,
      Pricing C B (L.high k) (stage m η α C k z) M (z.val*d) := by
  obtain ⟨d,hd,hd'⟩ := h.gap_at
  obtain ⟨M,hM,bd⟩ := L.bounded
  refine ⟨M+d,d,by positivity,hd,fun z => ⟨?_,?_⟩⟩
  · intro t
    by_cases ht : t ∈ C
    · simp [outside,ht,(h.vanish k t ht).2.1]
    simp only [outside,ht,↓reduceIte,mul_one]
    exact (bd k t).trans (le_add_of_nonneg_right hd.le)
  intro t
  by_cases ht : t ∈ C
  · by_cases hb : t ∈ B
    · have hz := ((h.correct z).vanish k t hb).1
      simp only [add,replace,Function.update_self] at hz
      simp [hz,outside,ht,hb]
    simp only [stage,segment,initialScore,ht,↓reduceIte,interp,mul_zero,zero_add,outside,hb,
      mul_one,zero_sub,← mul_neg]
    exact mul_le_mul_of_nonneg_left (hd' t ht hb) z.property.1
  have hn : t ∉ B := fun ht' => ht (h.sub ht')
  simp only [outside,ht,hn,↓reduceIte,mul_one]
  have zle : z.val*d ≤ d := mul_le_of_le_one_left hd.le z.property.2
  exact ((h.bound z t).2.trans (bd k t)).trans (by linarith)

theorem ready : (L.add C k (delta m η α k)).Ready G m η α B g := by
  obtain ⟨M,d,hM,hd,hp⟩ := h.pricing
  have p := hp endPoint
  change Pricing C B _ (segment _ _ ⟨1,zero_le_one,le_rfl⟩) M (1*d) at p
  rw [segment_one,one_mul] at p
  have ok := h.correct endPoint
  unfold stage endPoint at ok
  rw [segment_one] at ok
  exact ⟨ok,h.support _,h.valid.add h.free (h.sup.inactive h.free) h.sub
    (Subset.refl _) hM hd p,h.new_rates _,h.gap⟩

theorem uniform (hs : s ∈ B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ z : Segment, z ≠ startPoint →
      ((L.add C k (stage m η α C k z)).game r hr).Tested G B s := by
  obtain ⟨M,d,hM,hd,hp⟩ := h.pricing
  obtain ⟨N,hN,bn⟩ := L.bounded
  have low := h.valid.priced (d := L.high k) (g := d) h.free (h.sup.inactive h.free) h.sub
    (Subset.refl _) hM
  filter_upwards [low,(L.add C k (delta m η α k)).large h.gap N] with r lr sr
  intro hr z hz
  have hpos := mul_pos (segment_positive hz) hd
  have lo := lr _ _ hpos.le (mul_le_of_le_one_left hd.le z.property.2) (hp z)
  exact test (h.correct z) hr hpos lo hs
    ((h.new_rates _).high (h.correct z) (h.support _) bn) hN sr

#print axioms ready
#print axioms uniform
end Cut
end Scheme
end UE.Game.Nested
