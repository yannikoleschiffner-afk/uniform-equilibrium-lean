import UniformEquilibrium.AllocationGlobal
import UniformEquilibrium.BranchRegular

/-! Sufficient local hypotheses for the descent theorem in the usual
language of regular continuation and the top boxes. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

variable {Reg Arr : Obstacle I S}

omit [∀ s i, Nonempty (A s i)] in
theorem Data.Tuple.boxes (h : D.Tuple η V b W)
    (hb : ∀ s, ∀ x ∈ D.box η s, V s x < b) (s : S) (hs : ¬ G.Statewise s) :
    W s = D.box η s := by
  have eq : below (V s) (D.lo η s) (G.high s) b = D.box η s := by
    rw [below,← D.box_eq]
    exact Set.inter_eq_self_of_subset_left (fun x hx => hb s x hx)
  obtain ⟨x,hx,hc⟩ := (h s).2 hs
  rw [eq,D.box_eq] at hx hc
  rw [← hc,D.box_eq,(convex_Icc _ _).isPreconnected.connectedComponentIn hx]

theorem Descent.of_ascent (l : G.Landscape D η c V)
    (top : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
      ∀ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → W s = D.box η s) →
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K)
    (asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg a U K →
      ∃ L, D.Boundary η V Reg Arr b W L)
    (inc : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
      E.Approach Reg → E.Arrivals (Arr a))
    (birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
      E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
        F.Birth R → E.Protected (Arr a) H W → False) :
    Descent D η c V Reg Arr := by
  refine ⟨l,fun hb hn hall hw => top hb hn hw (hw.boxes hall),?_,inc,birth⟩
  intro a b U W ha hab hg hu hw hsub hn K ho
  obtain ⟨L,hl⟩ := asc ⟨l,ha,hab,hg,hu,hw,hsub⟩ K ho
  exact hn L hl

theorem Event.Approach.exclude {E : Event D η c V a U n}
    (h : E.Approach Reg)
    (ext : ∃ᶠ t in 𝓝[>] a, ∀ W, ∀ hw : D.Tuple η V t W, U ≤ W →
      t ∉ heights V (D.lo η) G.high → (∀ s, ¬ G.Statewise s → n s = hw.N s) →
        ∃ K, Reg t W K) : False := by
  obtain ⟨t,ht,W,hw,sub,hn,hi,ho⟩ := (ext.and_eventually h).exists
  obtain ⟨K,hK⟩ := ht W hw sub hn hi
  exact ho K hK

#print axioms Descent.of_ascent
end UE.Game
