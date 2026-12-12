import UniformEquilibrium.TopGuardianCertificate
import UniformEquilibrium.TopGuardianOccupation

/-! No guardian certificate can reach a level at which all member
components fill their boxes. It suffices that every floor is tight. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {η : ℝ} {α : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A}

omit [Fintype I] [Fintype S] in
theorem inside_baseline (ha : ∀ i, a i ∈ M i) {k : I} (hi : Internal k (M k) x) :
    baseline a k x ∈ rectangle M := by
  intro j d hd
  by_cases hj : j = k
  · subst j
    rw [baseline_own] at hd
    exact hi _ hd
  rw [baseline_other _ _ _ _ hj] at hd
  by_cases he : d = a j
  · exact he.symm ▸ ha j
  simp [Discounted.pure,he] at hd

namespace Certificate
variable (P : Certificate D η U α C J)
include P

def row (he : 0 < η) (hs : s ∈ C) (hM : M ∈ J s) (ha : ∀ i, a i ∈ M i)
    {k : I} (hk : Controls M k) : Row G D.m (ceiling α η) C s where
  k := k
  a := a
  D := M k
  stay := fun _ hd _ ht => P.stay hs hM (own_corner ha hd) ht
  excluded := ((P.layer he).contact s hs M hM).excluded hk ha
  strict := by
    intro x hi hp j hj d hd
    have test : Allowed G D.m (ceiling α η) s M (baseline a k x) := by
      refine ⟨inside_baseline ha hi,?_⟩
      intro i hv _ l hl z
      have eq : i = k := by_contra fun hn => hk i hn hv
      subst i
      simpa only [neg_zero] using hp _ hl z
    exact (P.tests s hs M hM _ test).outside he P.bound j d
      (fun h => hd (hk.single _ hj h (ha j)))

variable [Nonempty I]
theorem rows_at (he : 0 < η) (hs : s ∈ C) :
    Nonempty (Row G D.m (ceiling α η) C s) := by
  obtain ⟨M,hM⟩ := P.rows s hs
  have R := (P.layer he).contact s hs M hM
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨k,hk⟩ := R.controller (Classical.arbitrary I)
  exact ⟨P.row he hs hM ha hk⟩

theorem edge (he : 0 < η) (hs : s ∈ C) (h : Arc G J s t) :
    Edge G D.m (ceiling α η) C s t := by
  obtain ⟨M,hM,a,ha,ht⟩ := h
  obtain ⟨k,hk⟩ := ((P.layer he).contact s hs M hM).controller (Classical.arbitrary I)
  refine ⟨hs,P.row he hs hM ha hk,a k,ha k,?_⟩
  change 0 < (G.move s (Function.update a k (a k))).mass t
  rwa [Function.update_eq_self]

variable [∀ s i, Nonempty (A s i)]
theorem exclusion (he : 0 < η) (floors : ∀ s ∈ C, ∀ i, α i = D.lo η s i) : False := by
  have hc : ∀ s ∈ C, D.m s = ceiling α η := by
    intro s hs
    funext i
    rw [ceiling,floors s hs,Data.lo,sub_add_cancel]
  have connect (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) :
      Relation.ReflTransGen (Edge G D.m (ceiling α η) C) s t := by
    suffices h : ∀ u, Relation.ReflTransGen (Arc G J) s u →
        u ∈ C ∧ Relation.ReflTransGen (Edge G D.m (ceiling α η) C) s u from
      (h t (P.connect s hs t ht)).2
    intro u hu
    induction hu with
    | refl => exact ⟨hs,.refl⟩
    | tail _ h ih =>
      have hh := P.edge he ih.1 h
      obtain ⟨_,R,d,hd,ht⟩ := hh
      exact ⟨R.stay d hd _ ht,ih.2.tail (P.edge he ih.1 h)⟩
  obtain ⟨s,hs⟩ := P.ne
  exact P.active s hs (statewise D.floors D.caps hc (fun _ hx => P.rows_at he hx) connect s hs)

theorem top (he : 0 < η) (whole : ∀ s ∈ C, U s = D.box η s) : False := by
  refine P.exclusion he ?_
  intro s hs i
  have h : D.lo η s ∈ U s := by
    rw [whole s hs,Data.box_eq]
    exact ⟨le_rfl,fun j => (D.nondegenerate he.le s j).le⟩
  exact ((P.minima s hs).lower _ (subset_closure h) i).antisymm (P.box hs i).1

#print axioms top
end Certificate
end UE.Game.Guardian
