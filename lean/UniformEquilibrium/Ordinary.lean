import UniformEquilibrium.Foundation
import UniformEquilibrium.IndexScore
import UniformEquilibrium.OccupationMenu

/-! Ordinary continuation games at one public state. -/
noncomputable section
namespace UE.Game
open Finset Discounted Index Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- Scores are expected continuation rewards, with the current reward
omitted. -/
def ordinary (s : S) (u : S → I → ℝ) : Score A s :=
  fun x i d => (play i x d).mean (fun a => (G.move s a).mean (fun t => u t i))

def output (u : S → I → ℝ) (x : Mix A s) (i : I) : ℝ :=
  (transition G x).mean fun t => u t i

theorem output_mean (u : S → I → ℝ) (x : Mix A s) (i : I) :
    G.output u x i = (x i).mean (G.ordinary s u x i) := by
  rw [output, transition_mean, disintegrate i]
  rfl

theorem no_improvement {u : S → I → ℝ} {x : Mix A s}
    (h : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) :
    G.ordinary s u x i d ≤ G.output u x i := by
  rw [output_mean]
  exact (eqSet_iff _ _).mp h i d

theorem indifferent {u : S → I → ℝ} {x : Mix A s}
    (h : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    G.ordinary s u x i d = G.output u x i := by
  refine le_antisymm (G.no_improvement h i d) ?_
  rw [output_mean]
  exact ((x i).mono (g := fun _ => G.ordinary s u x i d) (h i d hd)).trans_eq ((x i).const _)

theorem continuous_ordinary (s : S) :
    Continuous (fun p : (S → I → ℝ) × Mix A s => G.ordinary s p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro d
  simp only [ordinary, Law.mean, play_mass]
  apply continuous_finsetSum
  intro a _
  refine Continuous.mul (continuous_const.mul (continuous_finsetProd _ ?_)) ?_
  · intro j _
    exact (continuous_mass (a j)).comp ((continuous_apply j).comp continuous_snd)
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul ((continuous_apply i).comp ((continuous_apply t).comp continuous_fst))

theorem continuous_output (s : S) :
    Continuous (fun p : (S → I → ℝ) × Mix A s => G.output p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [output_mean, Law.mean]
  apply continuous_finsetSum
  intro d _
  exact ((continuous_mass d).comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_apply d).comp ((continuous_apply i).comp (G.continuous_ordinary s)))

variable {G}
namespace Data
variable (D : G.Data)

def box (η : ℝ) (t : S) : Set (I → ℝ) :=
  {u | ∀ i, D.m t i - η ≤ u i ∧ u i ≤ G.B + 1}

def Inputs (η : ℝ) (u : S → I → ℝ) : Prop :=
  ∀ t, (G.Statewise t → u t = D.v t) ∧ (¬ G.Statewise t → u t ∈ D.box η t)

theorem box_compact (η : ℝ) (t : S) : IsCompact (D.box η t) := by
  have eq : D.box η t =
      Set.univ.pi (fun i => Set.Icc (D.m t i - η) (G.B + 1)) := by
    ext w
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ _)⟩
  rw [eq]
  exact isCompact_univ_pi (fun i => isCompact_Icc)

theorem box_abs {η : ℝ} {t : S} {w : I → ℝ} (lη : η ≤ 1) (hw : w ∈ D.box η t)
    (i : I) : |w i| ≤ G.B + 1 := by
  obtain ⟨hl, hh⟩ := hw i
  exact abs_le.mpr ⟨by linarith only [hl, lη, (abs_le.mp (D.bound t i)).1], hh⟩

theorem floor_le (t : S) (ht : G.Statewise t) (i : I) : D.m t i ≤ D.v t i :=
  D.floors.le_target (D.solved t ht) i

variable {D} {η : ℝ} {u : S → I → ℝ} {x : Mix A s}

theorem Inputs.box (h : D.Inputs η u) (hη : 0 ≤ η) (t : S) : u t ∈ D.box η t := by
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    intro i
    exact ⟨by linarith only [D.floor_le t ht i, hη],
      by linarith only [(abs_le.mp (D.vbound t i)).2]⟩
  exact (h t).2 ht

theorem Inputs.label (h : D.Inputs η u) (hη : 0 ≤ η) (lη : η ≤ 1) (t : S) :
    G.Label D.m η t (u t) := by
  constructor
  · intro ht
    rw [(h t).1 ht]
    exact D.solved t ht
  intro ht i
  have hw := (h t).2 ht
  exact ⟨by linarith only [(hw i).1, hη], by linarith only [D.box_abs lη hw i]⟩

theorem Inputs.safe (h : D.Inputs η u) (hη : 0 ≤ η)
    (he : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) :
    G.ordinary s D.m x i d ≤ G.output u x i + η := by
  have cmp : G.ordinary s D.m x i d ≤
      (play i x d).mean (fun a => (G.move s a).mean (fun t => u t i + η)) :=
    Law.mono _ fun a => Law.mono _ fun t => by linarith only [((h.box hη t) i).1]
  simp only [Law.add, Law.const] at cmp
  exact cmp.trans (add_le_add_left (G.no_improvement he i d) η)

theorem Inputs.output (h : D.Inputs η u) (hη : 0 ≤ η)
    (he : x ∈ eqSet (G.ordinary s u)) : G.output u x ∈ D.box η s := by
  intro i
  obtain ⟨d, hd⟩ := (D.recur s i).2 x
  have he' : D.m s i ≤ G.output u x i + η := hd.trans (h.safe hη he i d)
  exact ⟨by linarith only [he'], ((transition G x).mono
    (f := fun t => u t i) (g := fun _ => G.B + 1)
    (fun t => ((h.box hη t) i).2)).trans_eq ((transition G x).const _)⟩

theorem Inputs.feasible (h : D.Inputs η u) (hη : 0 ≤ η) (lη : η ≤ 1)
    (he : x ∈ eqSet (G.ordinary s u)) :
    G.Feasible D.m η x (fun _ => u) (G.output u x) := by
  refine ⟨fun _ _ => h.label hη lη, G.indifferent he, fun i d _ => ?_⟩
  exact (h.safe hη he i d).trans (by linarith only [hη])

#print axioms Inputs.feasible
end Data
end UE.Game
