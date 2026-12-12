import UniformEquilibrium.TopGuardianOmitted
import UniformEquilibrium.TopGuardianAscent
import UniformEquilibrium.BranchUpper

/-! Continuation through a level at which the member closures remain
single components. Exterior components may acquire extra branches.
The number of rows is preserved at every surviving state. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}

theorem Arrival.region (P : Arrival D η U α C J) (land : Landscape D η c V) :
    Region D η c V C α := by
  refine (P.layer land.small.1).region land P.active ?_ P.connect
  intro t ht
  have sub := P.inside t ht
  rw [Data.box_eq] at sub ⊢
  exact (P.minima t ht).bounds sub

theorem Pruned.floors (pr : Pruned G D.m (ceiling α η) C J B H) (hs : s ∈ B)
    (i : I) (he : α i = D.lo η s i) (t : S) (ht : t ∈ B) :
    α i = D.lo η t i := by
  have hh : i ∈ tight D.m (ceiling α η) s :=
    mem_filter.mpr ⟨mem_univ _,floor_iff.mpr he⟩
  rw [pr.common _ hs,← pr.common _ ht] at hh
  exact floor_iff.mp (mem_filter.mp hh).2

variable [∀ s i, Nonempty (A s i)]
namespace Arrival
variable (P : Arrival D η U α C J) (land : Landscape D η c V) (tu : LowerSets D η V a U α C)
include P land tu

theorem advance (pr : Pruned G D.m (ceiling α η) C J B H)
    (single : ∀ s ∈ B, closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W →
      ∃ β, Certificate D η W β B (trim G D.m (ceiling α η) J) := by
  obtain ⟨r,hr⟩ := pr.ne
  let L := closure (U r)
  have hl (s) (hs : s ∈ B) : L ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
    unfold L
    rw [P.common _ (pr.sub hr) _ (pr.sub hs)]
    exact single s hs
  have hm : Minima L α := (P.minima _ (pr.sub hr)).closure_eq
  have hfl : ∀ᶠ b in 𝓝[>] a, ∀ s ∈ B, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) b),
      (L ∩ X).Nonempty → ∀ β, Minima X β → ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs => land.upper_floors (hl _ hs) hm
  let Q : Set (I → ℝ) := {β | ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i →
    ∃ u, Exterior D η U B u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
      excess G B β u x i d < 0}
  have close : Q ∈ 𝓝 α := P.old_near tu pr.sub
  have same := (P.region land).upper_shared pr.sub hl hm (fun _ hs => pr.floors hs)
  filter_upwards [self_mem_nhdsWithin,hfl,same,land.upper_near (hl r hr) hm close]
    with b hb fl eq near W tw sub
  have part (s) (hs : s ∈ B) := (tw s).2 (P.active s (pr.sub hs))
  have meet (s) (hs : s ∈ B) : (L ∩ W s).Nonempty := by
    obtain ⟨z,hz⟩ := tu.ne s (pr.sub hs)
    exact ⟨z,subset_closure ((P.common _ (pr.sub hs) _ (pr.sub hr)) ▸ hz),sub s hz⟩
  have same' (s) (hs : s ∈ B) (t) (ht : t ∈ B) : W s = W t :=
    eq s hs t ht _ (part s hs) _ (part t ht) (meet s hs) (meet t ht)
  obtain ⟨β,hβ⟩ := part_minima (part r hr)
  have minima (s) (hs : s ∈ B) : Minima (W s) β := (same' r hr s hs) ▸ hβ
  have floors (s) (hs : s ∈ B) := fl s hs _ (part s hs) (meet s hs) β (minima s hs)
  have old : β ∈ Q := near _ (part r hr) (meet r hr) _ hβ
  have layer := P.layer land.small.1
  have conv := D.floors.converges D.caps
  refine ⟨β,pr.network P.toNetwork layer conv,same',?_,minima,?_,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact (part_subset (part s hs)).trans Set.inter_subset_left
  · intro s hs i hi t ht
    exact (floors t ht i).mpr (pr.floors hs i ((floors s hs i).mp hi) t ht)
  · intro s hs M hM
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
    obtain ⟨x,hx⟩ := (layer.contact s (pr.sub hs) N hN).kept_test conv
    exact ⟨x,hx.move (fun i h => floor_iff.mpr ((floors s hs i).mp (floor_iff.mp h)))⟩
  intro s hs M hM x hx i d hd
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
  have hx' := hx.move (γ := ceiling α η)
    (fun j h => floor_iff.mpr ((floors s hs j).mpr (floor_iff.mp h)))
  have ht := (layer.contact s (pr.sub hs) N hN).old_test conv hx'
  by_cases hin : d ∈ N i
  · exact P.omitted land tu tw hb sub pr hs hN (fun j => (floors s hs j).mpr) ht.1 hin hd
  obtain ⟨u,hu,low⟩ := old s (pr.sub hs) N hN i d hin
  exact ⟨u,hu.grow sub,low x ht⟩

theorem continue_above (single : ∀ s ∈ C, closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∃ (B : Finset S) (K : Menu A), B.Nonempty ∧ B ⊆ C ∧
      (∀ s ∈ B, (K s).card = (J s).card) ∧
      ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B K := by
  obtain ⟨B,H,pr⟩ := (P.layer land.small.1).prune (D.floors.converges D.caps)
  exact ⟨B,_,pr.ne,pr.sub,pr.count,P.advance land tu pr (fun s hs => single s (pr.sub hs))⟩

omit tu in
theorem persist (ts : D.Tuple η V a U)
    (single : ∀ s ∈ C, closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∃ (B : Finset S) (K : Menu A), B.Nonempty ∧ B ⊆ C ∧
      (∀ s ∈ B, (K s).card = (J s).card) ∧
      ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B K :=
  P.continue_above land (P.lower land ts) single

#print axioms persist
end Arrival
end UE.Game.Guardian
