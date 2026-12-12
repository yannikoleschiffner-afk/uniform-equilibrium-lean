import UniformEquilibrium.NestedIsolation

/-! Continuation of the zero-exit index. A change of class is permitted
if equilibria near a parameter test the same way against its old class.
The isolating neighborhood is local in the parameter. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Device
local instance {T : Type} [Fintype T] : MetricSpace (Law T) :=
  MetricSpace.induced Law.mass mass_injective inferInstance
variable [∀ s i, Nonempty (A s i)]
variable {P : Type} [MetricSpace P] {T : P → Device I S}
variable {K : P → Finset S}

def number (R : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  ind (R.score G s) (R.Z G C s)

structure Tracks (T : P → Device I S) (G : Game A) (K : P → Finset S) (s : S) : Prop where
  cont : Varies T
  stay : ∀ p, ∀ᶠ q in 𝓝 p, ∀ x ∈ eqSet ((T q).score G s),
    hazard G (K q) x = 0 ↔ hazard G (K p) x = 0
  localTest : ∀ p, ∀ x ∈ (T p).Z G (K p) s, ∀ᶠ v : P × Mix A s in 𝓝 (p,x),
    v.2 ∈ eqSet ((T v.1).score G s) → hazard G (K p) v.2 = 0

namespace Tracks
variable (h : Tracks T G K s)
include h

theorem scores : Continuous (fun v : P × Mix A s => (T v.1).score G s v.2) :=
  (h.cont.comp continuous_fst).score G continuous_snd

theorem graph : IsClosed {v : P × Mix A s | v.2 ∈ eqSet ((T v.1).score G s)} := by
  simp only [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun v : P × Mix A s => (T v.1).score G s)
    continuous_snd h.scores) continuous_snd

theorem zeros : IsClosed {v : P × Mix A s | v.2 ∈ (T v.1).Z G (K v.1) s} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  by_cases he : x ∈ eqSet ((T p).score G s)
  · have hn : hazard G (K p) x ≠ 0 := fun h0 => hx ⟨he,h0⟩
    have hc : Continuous (fun v : P × Mix A s => hazard G (K p) v.2) := by
      simp only [hazard,transition_mean]
      exact (continuous_joint_mean _).comp continuous_snd
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually (h.stay p),
      (hc.tendsto (p,x)).eventually (isClosed_singleton.isOpen_compl.mem_nhds hn)]
      with v hv ne
    exact fun h0 => ne ((hv v.2 h0.1).mp h0.2)
  exact mem_of_superset (h.graph.isOpen_compl.mem_nhds he) (fun _ hn hz => hn hz.1)

theorem others : IsClosed {v : P × Mix A s |
    v.2 ∈ eqSet ((T v.1).score G s) \ (T v.1).Z G (K v.1) s} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  by_cases he : x ∈ eqSet ((T p).score G s)
  · have hz : x ∈ (T p).Z G (K p) s := by_contra fun hn => hx ⟨he,hn⟩
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually (h.stay p),
      h.localTest p x hz] with v hv ht
    exact fun b => b.2 ⟨b.1,(hv v.2 b.1).mpr (ht b.1)⟩
  exact mem_of_superset (h.graph.isOpen_compl.mem_nhds he) (fun _ hn hz => hn hz.1)

theorem locally (p : P) :
    ∀ᶠ q in 𝓝 p, (T q).number G (K q) s = (T p).number G (K p) s :=
  ind_locally_constant (G := fun v => (T v).score G s)
    (B := fun v => (T v).Z G (K v) s) h.scores (fun _ => Set.inter_subset_left) h.zeros h.others p

theorem constant [PreconnectedSpace P] (p q : P) :
    (T p).number G (K p) s = (T q).number G (K q) s :=
  ind_constant (G := fun v => (T v).score G s)
    (B := fun v => (T v).Z G (K v) s) h.scores (fun _ => Set.inter_subset_left) h.zeros h.others p q

end Tracks

theorem Varies.tracks {β : P → I → ℝ} (h : Varies T)
    (hs : s ∈ C) (ok : ∀ p, (T p).Sound D.m η (β p) C)
    (ht : ∀ p, (T p).Tested G C s) : Tracks T G (fun _ => C) s := by
  refine ⟨h,fun _ => Eventually.of_forall fun _ _ _ => Iff.rfl,?_⟩
  intro p x hx
  have cf : ∀ a, Continuous (fun v : P × Mix A s => (T v.1).F G s v.2 a) :=
    fun a => (h.comp continuous_fst).corner G continuous_snd a
  have off : ∀ p x a, Esc G C s a = 0 → (T p).F G s x a = 0 := fun p => (ok p).off G
  filter_upwards [isolate h cf off hx (ht p) rfl] with v hv
  exact fun he => hv he ((ok v.1).positive hs he)

theorem Sound.isolated {R : Device I S} (h : R.Sound D.m η α C)
    (hs : s ∈ C) (ht : R.Tested G C s) :
    Isolated (R.score G s) (R.Z G C s) := by
  have tr : Tracks (fun _ : ℝ => R) G (fun _ => C) s :=
    (varies_const R).tracks (β := fun _ => α) hs (fun _ => h) (fun _ => ht)
  exact ⟨Set.inter_subset_left,R.closed _ _ _,tr.others.preimage
    ((continuous_const (y := (0:ℝ))).prodMk continuous_id)⟩

#print axioms Tracks.constant
#print axioms Sound.isolated
end Device
end UE.Game.Nested
