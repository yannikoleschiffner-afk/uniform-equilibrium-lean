import UniformEquilibrium.TopGuardianExclusion
import UniformEquilibrium.TopGuardianPairing
import UniformEquilibrium.AllocationBridge

/-! Regular and incoming guardian obstructions. At the incoming
boundary a floor reached in the open component must be shared, while
a floor first touched in its closure need not yet be shared. -/
noncomputable section
namespace UE.Game.Guardian
open Filter Topology Discounted Index Occupation Morse Finset
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

def Reg (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) : Obstacle I S :=
  fun a Y K => ∃ h : D.Tuple η V a Y, ∃ α J, Certificate D η Y α K J ∧
    ∀ s ∈ K, h.N s ≤ ((J s).card : ℝ)

def Bad (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) : Obstacle I S :=
  fun a Y K => ∃ h : D.Tuple η V a Y, ∃ α J, Arrival D η Y α K J ∧
    (∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) → ∀ t ∈ K, α i = D.lo η t i) ∧
    ∀ s ∈ K, h.N s ≤ ((J s).card : ℝ)

theorem Bad.nonempty (h : Bad D η V a Y K) : K.Nonempty := by
  obtain ⟨_,_,_,P,_⟩ := h
  exact P.ne

theorem Bad.common (h : Bad D η V a Y K) : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t := by
  obtain ⟨_,_,_,P,_⟩ := h
  exact P.common

theorem high [Nonempty I] (land : Landscape D η c V)
    (_hb : 0 < b) (_hn : b ∉ heights V (D.lo η) G.high) (hw : D.Tuple η V b W)
    (box : ∀ s, ¬ G.Statewise s → W s = D.box η s)
    (_hi : ∀ s, ¬ G.Statewise s → hw.N s = 1) (K : Finset S) : ¬ Reg D η V b W K := by
  rintro ⟨_,_,_,P,_⟩
  exact P.top land.small.1 (fun s hs => box s (P.active s hs))

theorem ascent (R : Regular D η c V a b U W) (K : Finset S)
    (h : Reg D η V a U K) :
    ∃ B, D.Boundary η V (Reg D η V) (Bad D η V) b W B := by
  obtain ⟨_,α,J,P,count⟩ := h
  obtain ⟨β,Q⟩ := P.ascent R
  have num (s : S) (hs : s ∈ K) : R.upper.N s ≤ ((J s).card : ℝ) := by
    rw [← R.indices (P.active s hs)]
    exact count s hs
  refine ⟨K,?_⟩
  by_cases event : b ∈ heights V (D.lo η) G.high
  · rw [Data.Boundary,ite_eq_left event]
    refine ⟨R.upper,β,J,Q,?_,num⟩
    intro s hs i hi t ht
    have act := P.active s hs
    obtain ⟨z,hz,hzi⟩ := (R.land.generic.floor_iff R.land.potential.smooth R.lt
      R.gap ((R.lower s).2 act) ((R.upper s).2 act) (R.sub s) i).mpr hi
    have he : α i = D.lo η s i :=
      ((P.minima s hs).lower z (subset_closure hz) i).trans_eq hzi |>.antisymm (P.box hs i).1
    have lower := (Q.minima t ht).le (P.minima t ht) (R.sub t) i
    have mem := Q.inside t ht
    rw [Data.box_eq] at mem
    exact (lower.trans_eq (P.shared s hs i he t ht)).antisymm
      (((Q.minima t ht).bounds mem).1 i)
  rw [Data.Boundary,ite_eq_right event]
  have gap (r) (hr : r ∈ Set.Icc a b) : r ∉ heights V (D.lo η) G.high := by
    rcases hr.2.eq_or_lt with he | h
    · exact he.symm ▸ event
    exact R.gap _ ⟨hr.1,h⟩
  have hf (s) (hs : s ∈ K) := R.land.generic.minima_floor_iff R.land.potential.smooth
    R.lt gap ((R.lower s).2 (P.active s hs)) ((R.upper s).2 (P.active s hs))
      (R.sub s) (P.minima s hs) (Q.minima s hs)
  refine ⟨R.upper,β,J,Q.certificate ?_,num⟩
  intro s hs i hi t ht
  exact (hf t ht i).mp (P.shared s hs i ((hf s hs i).mpr hi) t ht)

theorem no_persistence (E : Event D η c V a U n) (h : E.Approach (Reg D η V)) :
    ¬ Persists D η V a U n := by
  rintro ⟨B,J,_,num,ev⟩
  obtain ⟨t,up,W,hw,sub,_,ind,good⟩ := (ev.and h).exists
  obtain ⟨α,P⟩ := up W hw sub
  exact good B ⟨hw,α,J,P,fun s hs => (ind s (P.active s hs)).symm.le.trans (num s hs)⟩

#print axioms high
#print axioms ascent
#print axioms no_persistence
end UE.Game.Guardian
