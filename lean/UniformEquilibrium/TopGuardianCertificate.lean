import UniformEquilibrium.TopGuardianCommon
import UniformEquilibrium.BranchShared

/-! The strengthened guardian certificate. Witnesses may depend both on
the outside action and on the protecting distribution. Tests are stated
in unnormalized form so that they can be passed through a limit. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}

def Exterior (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ))
    (C : Finset S) (u : S → I → ℝ) :=
  ∀ t ∉ C, (G.Statewise t → u t = D.v t) ∧
    (¬ G.Statewise t → u t ∈ U t ∧ u t ∈ interior (D.box η t))

def excess (G : Game A) (C : Finset S) (α : I → ℝ)
    (u : S → I → ℝ) (x : Mix A s) (i : I) (d : A s i) :=
  (transition G (Function.update x i (Discounted.pure d))).mean fun t =>
    if t ∈ C then 0 else u t i - α i

def Allowed (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S)
    (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  x ∈ rectangle M ∧ ∀ k, 1 < (M k).card → m s k = c k →
    ∀ i, i ≠ k → ∀ d, 0 ≤ (play i x d).mean (reference G m c s k)

def Strict (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0

structure Network (G : Game A) (C : Finset S) (J : Menu A) : Prop where
  ne : C.Nonempty
  active : ∀ s ∈ C, ¬ G.Statewise s
  rows : ∀ s ∈ C, (J s).Nonempty
  separate : ∀ s ∈ C, Separate J s
  unique : ∀ s ∈ C, ∀ M ∈ J s, ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  targets : ∀ s ∈ C, ∀ M ∈ J s, ∀ a : Joint A s, (∀ i, a i ∈ M i) →
    ∃ t ∈ C, (G.move s a).mass t = 1
  exits : ∀ s ∈ C, ∀ M ∈ J s, ∀ a : Joint A s, (∀ i, a i ∈ M i) →
    ∀ i d, d ∉ M i → ∃ t ∉ C, 0 < (G.move s (Function.update a i d)).mass t
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Arc G J) s t

structure Certificate (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) : Prop extends Network G C J where
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  inside : ∀ s ∈ C, U s ⊆ D.box η s
  minima : ∀ s ∈ C, Minima (U s) α
  shared : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i
  prepared : ∀ s ∈ C, ∀ M ∈ J s, ∃ x, Allowed G D.m (ceiling α η) s M x
  tests : ∀ s ∈ C, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    Strict D η U α C s M x

theorem Network.stay (N : Network G C J) (hs : s ∈ C) (hM : M ∈ J s)
    (ha : ∀ i, a i ∈ M i) (ht : 0 < (G.move s a).mass t) : t ∈ C := by
  obtain ⟨z,hz,he⟩ := N.targets s hs M hM a ha
  exact (Law.mass_one_unique _ he ht).symm ▸ hz

theorem Exterior.lower (he : 0 < η) (h : Exterior D η U C u) (ht : t ∉ C) (i : I) :
    D.m t i - η < u t i := by
  by_cases hs : G.Statewise t
  · rw [(h t ht).1 hs]
    exact (sub_lt_self _ he).trans_le (D.floor_le _ hs _)
  exact (Data.mem_interior_box.mp ((h t ht).2 hs).2 i).1

theorem Strict.outside (he : 0 < η) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (h : Strict D η U α C s M x) : Outside G D.m (ceiling α η) s M x := by
  intro i d hd
  obtain ⟨u,hu,low⟩ := h i d hd
  unfold reference play
  rw [Law.sub,Law.const,← transition_mean,← Law.const
    (transition G (Function.update x i (Discounted.pure d))) (ceiling α η i),← Law.sub]
  refine lt_of_le_of_lt (Law.mono _ ?_) low
  intro t
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht]
    exact sub_nonpos.mpr (box t ht i)
  rw [ite_eq_right ht]
  unfold ceiling
  linarith only [hu.lower he ht i]

namespace Certificate
variable (P : Certificate D η U α C J)
include P

theorem box (hs : s ∈ C) : α ∈ D.box η s := by
  rw [Data.box_eq]
  have sub := P.inside s hs
  rw [Data.box_eq] at sub
  exact (P.minima s hs).bounds sub

theorem bound (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling α η i :=
  sub_le_iff_le_add.mp (P.box hs i).1

theorem layer (he : 0 < η) : Layer G D.m (ceiling α η) C J := by
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  exact ⟨P.bound,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,(P.tests s hs M hM x hx).outside he P.bound⟩

theorem region (land : Landscape D η b V) : Region D η b V C α :=
  (P.layer land.small.1).region land P.active (fun _ hs => P.box hs) P.connect

#print axioms region
end Certificate
end UE.Game.Guardian
