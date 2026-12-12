import UniformEquilibrium.NestedAscent
import UniformEquilibrium.NestedIncomingDescent
import UniformEquilibrium.ArticleTarget

/-! Uniform equilibrium in finite stochastic games with public states
and actions. The proof uses a single behavioral profile for all
sufficiently long averages and sufficiently patient discounts. -/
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


theorem persist (land : G.Landscape D η c V)
    (p : P.Present D η V b U α C v g) (hc : P.plan.Covered D.m η α C)
    (gap : P.Gaps G V b C g) (com : G.StrongComm D.m α η C)
    (closed : ∀ t ∈ C, U t ∈ parts (through (V t) (D.lo η t) (G.high t) b)) :
    ∀ᶠ r in 𝓝[>] b, ∀ W, ∀ tu : D.Tuple η V r W, U ≤ W →
      (∀ s, ¬ G.Statewise s → v s = tu.N s) → Reg D η V r W C := by
  have reg := p.comm.region land p.live (fun t ht => by
    rw [Data.box_eq]
    exact (p.minima t ht).bounds ((part_subset (closed t ht)).trans Set.inter_subset_left))
  have travel : P.Travel D η c V b U α α C v g :=
    ⟨⟨p.toState,le_rfl,reg,p.comm,p.minima,p.common,gap⟩,hc,p.credit⟩
  have part (t : S) (ht : t ∈ C) :
      closure (U t) ∈ parts (through (V t) (D.lo η t) (G.high t) b) := by
    rw [(part_closed (closed t ht)
      (through_closed (land.potential.smooth t).continuous _ _ _)).closure_eq]
    exact closed t ht
  filter_upwards [travel.forward com part] with r up W tu sub eq
  obtain ⟨β,tr⟩ := up W tu sub
  obtain ⟨Q,hQ,cov⟩ := tr.real
  exact ⟨tu,Q,β,g,hQ.number (fun s hs => eq s (p.live s hs)),cov⟩

theorem sources (land : G.Landscape D η c V) :
    Sources D η c V (Reg D η V) (Arr D η V) :=
  sources_of land File.ascent (persist land)

end UE.Game.Nested

namespace UE.Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

theorem uniform_exists (G : Game A) : G.Uniform := by
  apply G.of_statewise
  intro s
  rcases isEmpty_or_nonempty I with emp | players
  · intro ε _
    exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i,1,Nat.one_pos,
      fun _ _ i => isEmptyElim i⟩
  obtain ⟨D,δ,c,hd,_,_,choose⟩ := G.landscape
  obtain ⟨V,land⟩ := choose δ hd le_rfl
  exact (Nested.sources land).solved s

theorem uniform_profile (G : Game A) :
    ∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s, (∀ n ≥ N, G.Pass s σ (v s) ε (fun u => avg u n)) ∧
           (∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s σ (v s) ε (fun u => disc u q)) :=
  G.onePlan.mp G.uniform_exists

#print axioms Nested.sources
#print axioms uniform_exists
#print axioms uniform_profile
end UE.Game

theorem UE.main : UE.Game.Target := by
  intro I S _ _ _ _ _ A _ _ G
  exact G.uniform_exists

namespace UE.Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {R : ℝ}

/-- The payoff and deviation bounds with the manuscript's quantifiers. -/
theorem uniform_equilibrium [∀ s i, Nonempty (A s i)] (hr : ∀ s a i, |G.reward s a i| ≤ R) :
    ∃ v : S → I → ℝ, (∀ s i, |v s i| ≤ R) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧
      ∀ s, (∀ n ≥ N, ∀ i, |avg (G.stream s σ i) n - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, avg (G.stream s (Function.update σ i τ) i) n ≤
          avg (G.stream s σ i) n + ε) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ i, |disc (G.stream s σ i) q - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, disc (G.stream s (Function.update σ i τ) i) q ≤
          disc (G.stream s σ i) q + ε) :=
  (G.articleTarget hr).mp G.uniform_exists

#print axioms uniform_equilibrium
end UE.Game
#print axioms UE.main
