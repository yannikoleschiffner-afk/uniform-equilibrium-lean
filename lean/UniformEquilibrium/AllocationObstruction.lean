import UniformEquilibrium.AllocationOffers
import UniformEquilibrium.AllocationDescent
import UniformEquilibrium.AllocationCompletion

/-! No-crossing induction at a simultaneous critical level. An obstruction
is indexed by its support and by a completed strict tuple. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} 
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

variable {F : Phase D η c V a U n w H u W} {X K : Finset S}
variable {Y : S → Set (I → ℝ)}
variable {Ob : (S → Set (I → ℝ)) → Finset S → Prop}

namespace Event

def Protected (_E : Event D η c V a U n)
    (Ob : (S → Set (I → ℝ)) → Finset S → Prop) (H : Finset S) (W : S → Set (I → ℝ)) : Prop :=
  ∀ Y, ∀ h : Completion D η V a U H W Y, (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) →
    ∀ K, Ob Y K → K ⊆ H

end Event

namespace Phase.Switch
variable (L : F.Switch R)

theorem one_color
    (h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y)
    (kr : K ⊆ R) (same : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t) : Disjoint K X ∨ K ⊆ X := by
  by_cases hn : Disjoint K X
  · exact Or.inl hn
  obtain ⟨s,hs,hx⟩ := Finset.not_disjoint_iff.mp hn
  right
  intro t ht
  by_contra hn
  have he := same s hs t ht
  rw [h.chose (kr hs),h.chose (kr ht)] at he
  simp only [side,hx,hn,↓reduceIte] at he
  have hp := (L.inside s (kr hs)).1
  have ht' : L.z₁ ∈ L.neg t := he ▸ hp
  exact L.ne t (kr ht) (part_eq_of_meet (L.poles _ (kr ht)).plus (L.poles _ (kr ht)).minus
    (L.inside t (kr ht)).1 ht')

include L in
theorem captured (kh : K ⊆ H) (h : G.Communicates D.m w (3*η) K)
    (hs : s ∈ K) (hr : s ∈ R) : K ⊆ R := by
  intro t ht
  have hp := h s hs t ht
  clear ht
  induction hp with
  | refl => exact hr
  | @tail x y _ hh ih =>
    obtain ⟨hx,z,hz,hy⟩ := hh
    exact L.block.bottom.2.2.1 _ ih _ ⟨kh hx,z,⟨fun _ h => kh (hz.1 _ h),hz.2⟩,hy⟩

/-- Each arriving obstruction supplies enough different top rectangles at
each of its states. The supplies are uniform over all completions. -/
def Supplies (O : L.Offers) (Ob : (S → Set (I → ℝ)) → Finset S → Prop) : Prop :=
  ∀ X ⊆ R, ∀ Y, ∀ h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y,
    (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) → ∀ K ⊆ R, Ob Y K →
      ∀ s ∈ K, h.tuple.N s ≤ ((O.rows s X K).card : ℝ)

end Phase.Switch

namespace Event
variable {E : Event D η c V a U n}

/-- Requirements on obstructions arriving from below. The support may
depend on the completed tuple. All witness counts refer to actual lower
indices, not estimates at the event. -/
structure Arrivals (E : Event D η c V a U n)
    (Ob : (S → Set (I → ℝ)) → Finset S → Prop) : Prop where
  start : ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
    (∀ s ∉ H, U s = closure (W s)) → E.Protected Ob H W
  nonempty : ∀ {Y K}, Ob Y K → K.Nonempty
  common : ∀ {Y K}, Ob Y K → ∀ s ∈ K, ∀ t ∈ K, Y s = Y t
  lift : ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
    E.Protected Ob H W → ∀ Y, ∀ h : Completion D η V a U H W Y,
      (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) → ∀ K ⊆ H, Ob Y K →
        (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3*η) K
  rows : ∀ {w H u W R} {F : Phase D η c V a U n w H u W}, E.Protected Ob H W →
    ∀ L : F.Switch R, ∃ O : L.Offers, L.Supplies O Ob ∧ O.Pairing

theorem Arrivals.rules (r : E.Arrivals Ob) : E.Rules (E.Protected Ob) := by
  refine ⟨r.start,?_,?_⟩
  · intro w H u W s F hg hs hno z M step Y h hp K ob
    have old := h.earlier step.sub
    have kh := hg _ old hp K ob
    have ht := (r.lift F hg Y old hp K kh ob).1
    refine fun t htk => Finset.mem_sdiff.mpr ⟨kh htk,fun he => ?_⟩
    obtain rfl := Finset.mem_singleton.mp he
    obtain ⟨x,hx,stay⟩ := ht _ htk
    exact hno x hx stay
  intro w H u W R F hg L
  obtain ⟨O,ho,pair⟩ := r.rows hg L
  obtain ⟨X,xr,hx,tests⟩ := O.select pair
  refine ⟨X,xr,hx,?_⟩
  intro Y h hp K ob
  have old := h.earlier L.block.sub
  have kh := hg _ old hp K ob
  have comm := (r.lift F hg Y old hp K kh ob).2
  refine fun s hs => Finset.mem_sdiff.mpr ⟨kh hs,fun hr => ?_⟩
  have kr := L.captured kh comm hs hr
  have color := L.one_color h kr (r.common ob)
  obtain ⟨t,ht,small⟩ := tests K kr (r.nonempty ob) color
  have large := ho X xr Y h hp K kr ob t ht
  rw [Completion.index L h (kr ht)] at large
  exact small.not_ge large

theorem descend_arrivals (r : E.Arrivals Ob) :
    (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧
      ∀ K, ¬ Ob W K) ∨ ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W,
        F.Birth R ∧ E.Protected Ob H W := by
  rcases E.descend_with r.rules with ⟨W,hw,sub,hp,hg⟩ | hb
  · refine Or.inl ⟨W,hw,sub,hp,fun K h => ?_⟩
    have ht : Completion D η V a U ∅ W W := ⟨hw,sub,fun _ _ => rfl⟩
    obtain ⟨s,hs⟩ := r.nonempty h
    exact Finset.notMem_empty _ (hg _ ht hp _ h hs)
  exact Or.inr hb

#print axioms Arrivals.rules
#print axioms descend_arrivals
end Event
end UE.Game
