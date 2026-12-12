import UniformEquilibrium.AllocationPlan

/-! Finite descent at one simultaneous event. The induction allows an
additional predicate of the pending set and the frozen components.
With the trivial predicate it gives unconditional descent for the indices,
or identifies an actual birth block. -/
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

namespace Event
variable {Good : Finset S → (S → Set (I → ℝ)) → Prop}

/-- What is needed in addition to positivity for a stronger descent invariant. -/
structure Rules (_E : Event D η c V a U n) (Good : Finset S → (S → Set (I → ℝ)) → Prop) :
    Prop where
  start : ∀ {w H u W}, Phase D η c V a U n w H u W →
    (∀ s ∉ H, U s = closure (W s)) → Good H W
  transient : ∀ {w H u W s} (F : Phase D η c V a U n w H u W),
    Good H W → s ∈ H → (∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays H x) →
    ∀ {z M}, F.Step {s} z M → Good (H \ {s}) (Phase.add {s} M W)
  binary : ∀ {w H u W R} {F : Phase D η c V a U n w H u W},
    Good H W → ∀ L : F.Switch R, ∃ X ⊆ R, (∀ s ∈ R, 0 < L.value s X) ∧
      Good (H \ R) (Phase.add R (L.side X) W)

/-- Either reach a strict tuple or exhibit a pending bottom block of births. -/
def Outcome (_E : Event D η c V a U n) (Good : Finset S → (S → Set (I → ℝ)) → Prop) : Prop :=
  (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧ Good ∅ W) ∨
    ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W, F.Birth R ∧ Good H W

theorem descend_with (E : Event D η c V a U n) (rules : E.Rules Good) : E.Outcome Good := by
  obtain ⟨w,H,u,W,F,hs⟩ := E.start
  have hg := rules.start F hs
  suffices ∀ k : ℕ, ∀ {H : Finset S} {u W}, H.card ≤ k → (F : Phase D η c V a U n w H u W) →
      Good H W → E.Outcome Good from this _ le_rfl F hg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H u W hk F hg
    by_cases hn : H.Nonempty
    · by_cases ht : F.AllTop
      · obtain ⟨R,B⟩ := F.toPending.block hn
        rcases F.split ht B with hb | hL
        · exact Or.inr ⟨w,H,u,W,R,F,hb,hg⟩
        obtain ⟨L⟩ := hL
        obtain ⟨X,_,hp,hh⟩ := rules.binary hg L
        have r := L.freeze hp
        exact ih _ (r.smaller.trans_le hk) le_rfl r.advance hh
      unfold Phase.AllTop at ht
      push Not at ht
      obtain ⟨s,hs,hno⟩ := ht
      obtain ⟨z,M,r⟩ := F.transient hs hno
      exact ih _ (r.smaller.trans_le hk) le_rfl r.advance (rules.transient F hg hs hno r)
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨hw,sub,pos⟩ := F.finish he
    exact Or.inl ⟨W,hw,sub,pos,he ▸ hg⟩

theorem descend (E : Event D η c V a U n) :
    (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → 0 < hw.N s) ∨
    ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W, F.Birth R := by
  have hr : E.Rules (fun _ _ => True) := by
    constructor
    · intros; trivial
    · intros; trivial
    intro w H u W R F _ L
    obtain ⟨X,hx,hp⟩ := L.positive
    exact ⟨X,hx,hp,trivial⟩
  simpa only [Outcome,and_true] using E.descend_with hr

#print axioms descend_with
#print axioms descend
end Event
end UE.Game
