import UniformEquilibrium.NestedIncomingCount
import UniformEquilibrium.TopGuardianIntegration

/-! Simultaneous descent. Both obstruction types use the same pool,
hence the same pairing exclusion, even when the two incoming witnesses
at a row have different types. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

variable {R : Finset S} {Reg Arr : Obstacle I S}

def combine (A B : Obstacle I S) : Obstacle I S := fun a Y C => A a Y C ∨ B a Y C

theorem approaches {E : Event D η c V a U n} {P Q : Obstacle I S}
    (h : E.Approach (combine P Q)) : E.Approach P ∧ E.Approach Q := by
  constructor
  · filter_upwards [h] with t ht
    obtain ⟨Y,hy,sub,hn,hi,good⟩ := ht
    exact ⟨Y,hy,sub,hn,hi,fun K hK => good K (.inl hK)⟩
  filter_upwards [h] with t ht
  obtain ⟨Y,hy,sub,hn,hi,good⟩ := ht
  exact ⟨Y,hy,sub,hn,hi,fun K hK => good K (.inr hK)⟩

theorem protected_parts {E : Event D η c V a U n} {P Q : Obstacle I S}
    (h : E.Protected (combine P Q a) H W) :
    E.Protected (P a) H W ∧ E.Protected (Q a) H W :=
  ⟨fun Y hy hp K ob => h Y hy hp K (.inl ob),fun Y hy hp K ob => h Y hy hp K (.inr ob)⟩

namespace Sources
variable (P : Sources D η c V Reg Arr)
include P

theorem supplies (L : F.Switch R) : L.Supplies L.pool (Arr a) := by
  apply L.supplies
  intro X _ Y hy hp K sub ob s hs
  have h := hy.earlier L.block.sub
  have arr := P.arrival F h hp (sub.trans L.block.sub) ob
  obtain ⟨B,hB,num,rows⟩ := arr.count L h sub hs
  refine ⟨B,hB,num,?_⟩
  intro M hm
  obtain ⟨D',α,rr,mins,rest⟩ := rows M hm
  exact ⟨D',α,rr,fun t ht => P.common ob t ht s hs,mins,rest⟩

theorem arrivals (E : Event D η c V a U n) (ha : a ∈ heights V (D.lo η) G.high)
    (h : E.Approach (combine Reg (Guardian.Reg D η V))) :
    E.Arrivals (combine Arr (Guardian.Bad D η V) a) := by
  obtain ⟨h₁,h₂⟩ := approaches h
  have avoid := Guardian.no_persistence E h₂
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w H u W F one Y hy hp K ob
    exact ob.elim (P.start E ha h₁ F one Y hy hp K) (Guardian.start E avoid F one Y hy hp K)
  · intro Y K ob
    exact ob.elim P.nonempty Guardian.Bad.nonempty
  · intro Y K ob
    exact ob.elim P.common Guardian.Bad.common
  · intro w H u W F prior Y hy hp K kh ob
    rcases ob with hK | hK
    · exact (P.arrival F hy hp kh hK).lift F hy hp kh (P.nonempty hK)
    exact Guardian.lift E F (protected_parts prior).2 Y hy hp K kh hK
  intro w H u W R F _ L
  have cert : L.pool.Certified := fun _ _ _ _ hM => L.pool_mem hM
  refine ⟨L.pool,?_,cert.pairing avoid⟩
  intro X xr Y hy hp K kr ob s hs
  rcases ob with ob | ob
  · exact P.supplies L X xr Y hy hp K kr ob s hs
  exact Guardian.supplies L X xr Y hy hp K kr ob s hs

variable [Nonempty I]

theorem descent :
    Descent D η c V (combine Reg (Guardian.Reg D η V)) (combine Arr (Guardian.Bad D η V)) := by
  refine Descent.of_ascent P.land ?_ ?_ (fun E ha h => P.arrivals E ha h) ?_
  · intro b W hp hn hw box hi K hk
    exact hk.elim (P.top hp hn hw box hi K) (Guardian.high P.land hp hn hw box hi K)
  · intro a b Y W R K ob
    rcases ob with ob | ob
    · obtain ⟨B,hB⟩ := P.asc R K ob
      refine ⟨B,?_⟩
      unfold Data.Boundary at *
      split at hB <;> rename_i hh
      · rw [ite_eq_left hh]; exact Or.inl hB
      rw [ite_eq_right hh]; exact Or.inl hB
    obtain ⟨B,hB⟩ := Guardian.ascent R K ob
    refine ⟨B,?_⟩
    unfold Data.Boundary at *
    split at hB <;> rename_i hh
    · rw [ite_eq_left hh]; exact Or.inr hB
    rw [ite_eq_right hh]; exact Or.inr hB
  intro a U n E ha h w H u W R F birth prior
  exact P.birth E ha (approaches h).1 F birth (protected_parts prior).1

theorem solved (s : S) : G.Statewise s := P.descent.solved s

#print axioms solved
end Sources
end UE.Game.Nested
