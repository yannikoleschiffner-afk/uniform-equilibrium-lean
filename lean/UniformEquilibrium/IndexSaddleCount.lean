import UniformEquilibrium.IndexSaddle
import UniformEquilibrium.NestedFamily

/-! Add the disjoint local saddle indices. With a fixed finite collection
of rectangles, the sets contributing one can be held fixed on a cofinal
set of cutoffs, hence the tests have simultaneous strict witnesses. -/
noncomputable section
namespace UE.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

variable [∀ s i, Nonempty (A s i)]
variable {J : Finset (∀ i, Finset (A s i))}

def pieces (T : Device I S) (G : Game A) (s : S) (J : Finset (∀ i, Finset (A s i))) :
    Set (Mix A s) := {x | ∃ M ∈ J, x ∈ localSet T G s M}

theorem partition (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hw : ∀ M ∈ J, Wall G C s M)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N)) :
    Isolated (T.score G s) (pieces T G s J) ∧
    ind (T.score G s) (pieces T G s J) = ∑ M ∈ J, localIndex T G s M := by
  induction J using Finset.induction_on with
  | empty =>
    have eq : pieces T G s ∅ = ∅ := by ext x; simp [pieces]
    rw [eq,ind_empty (T.continuous_score G s)]
    exact ⟨⟨Set.empty_subset _,isClosed_empty,by simpa using isClosed_eqSet (T.continuous_score G s)⟩,by simp⟩
  | @insert M J hm ih =>
    have hi := Finset.mem_insert_self M J
    have hj : J ⊆ insert M J := Finset.subset_insert M J
    obtain ⟨h₁,h₂⟩ := ih (fun _ hm => hw _ (hj hm))
      (fun A ha N hn => hd _ (hj ha) _ (hj hn))
    have hc : Isolated (T.score G s) (localSet T G s M) := by
      obtain ⟨x,_⟩ := (Index.eqSet_nonempty (T.continuous_score G s))
      exact ((hw _ hi).stability h loss hs false x (by simp)).1
    have dis : Disjoint (localSet T G s M) (pieces T G s J) := by
      refine Set.disjoint_left.mpr ?_
      rintro x hx ⟨N,hn,hy⟩
      exact Set.disjoint_left.mp (hd M hi N (hj hn) (fun he => hm (he.symm ▸ hn))) hx.2 hy.2
    have eq : pieces T G s (insert M J) = localSet T G s M ∪ pieces T G s J := by
      ext x
      simp [pieces]
    rw [eq,ind_union (T.continuous_score G s) hc h₁ dis,h₂,Finset.sum_insert hm]
    refine ⟨⟨Set.union_subset hc.1 h₁.1,hc.2.1.union h₁.2.1,?_⟩,rfl⟩
    rw [show eqSet (T.score G s) \ (localSet T G s M ∪ pieces T G s J) =
      (eqSet (T.score G s) \ localSet T G s M) ∩ (eqSet (T.score G s) \ pieces T G s J) by
        ext x; simp; tauto]
    exact hc.2.2.inter h₁.2.2

theorem count (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hw : ∀ M ∈ J, Wall G C s M)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (cover : ∀ x ∈ T.Z G C s, ∃ M ∈ J, x ∈ rectangle M) :
    ∃ K ⊆ J, T.number G C s = (K.card : ℝ) ∧ ∀ M ∈ K,
      (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict T G s M z := by
  have eq : T.Z G C s = pieces T G s J := by
    ext x
    constructor
    · intro hx
      obtain ⟨M,hm,hM⟩ := cover x hx
      exact ⟨M,hm,hx.1,hM⟩
    rintro ⟨M,hM,hx⟩
    exact ⟨hx.1,hazard_zero ((hw M hM).stays hx.2)⟩
  let K := J.filter fun M => localIndex T G s M ≠ 0
  have valid (M) (hM : M ∈ K) := ((hw M (mem_filter.mp hM).1).index h loss hs hm box).resolve_left
    (mem_filter.mp hM).2
  refine ⟨K,filter_subset _ _,?_,fun M hM => (valid M hM).2⟩
  rw [Device.number,eq,(partition h loss hs hw hd).2]
  calc
    _ = ∑ M ∈ K, localIndex T G s M :=
      (Finset.sum_subset (filter_subset _ _) fun M hM hnot => by_contra fun hn =>
        hnot (mem_filter.mpr ⟨hM,hn⟩)).symm
    _ = ∑ _M ∈ K, (1:ℝ) := Finset.sum_congr rfl fun M hM => (valid M hM).1
    _ = _ := by simp

#print axioms count
end UE.Game.Saddle
