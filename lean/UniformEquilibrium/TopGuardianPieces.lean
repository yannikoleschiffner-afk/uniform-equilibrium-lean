import UniformEquilibrium.TopGuardianProjection
import UniformEquilibrium.TopGuardianOmitted

/-! Replace the original lower member sets with the common sink. Both
lower rows can now be tested using the selected upper label sets, with
each row still compared against its own coordinate minima. -/
noncomputable section
namespace UE.Game.Phase.Switch.Offers
open Filter Topology Discounted Index Occupation Morse Finset Guardian
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {H R : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K C : Finset S}
variable {L : F.Switch R} {O : L.Offers} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {z : Joint A s}

structure Piece (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (C : Finset S)
    (s : S) (M N : ∀ i, Finset (A s i)) (α : I → ℝ) : Prop where
  sub : ∀ i, N i ⊆ M i
  prepared : ∃ x, Allowed G D.m (ceiling α η) s N x
  tests : ∀ x, Allowed G D.m (ceiling α η) s N x → Strict D η U α C s N x

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem pieces (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hp : Minima (L.pos s) α) (hn : Minima (L.neg s) β) :
    ∃ (M₀ M₁ : ∀ i, Finset (A s i)),
      Piece D η U C s M M₀ β ∧ Piece D η U C s M M₁ α ∧
      (∀ i, O.row X Y E K s M i ⊆ M₀ i) ∧ (∀ i, O.row X Y E K s M i ⊆ M₁ i) ∧
      O.row X Y E K s M = if (G.switchRow s L.e M).highOne then M₀ else M₁ := by
  obtain ⟨B,hB,_,W₀,M₀,δ,h₀,r₀,e₀,same₀,hm₀,pre₀,test₀⟩ := P.left hs hM
  obtain ⟨T,hT,_,W₁,M₁,γ,h₁,r₁,e₁,same₁,hm₁,pre₁,test₁⟩ := P.right hs hM
  have neg (t) (ht : t ∈ C) : W₀ t = L.neg s := by
    rw [h₀.chose (P.cr ht),side,ite_eq_right
      (mem_sdiff.mp (P.ey (mem_inter.mp (P.sub ht)).1)).2]
    exact (P.same hs ht).1
  have pos (t) (ht : t ∈ C) : W₁ t = L.pos s := by
    rw [h₁.chose (P.cr ht),side,ite_eq_left
      (mem_sdiff.mp (P.ky (mem_inter.mp (P.sub ht)).2)).1]
    exact (P.same hs ht).2
  have hm₀' : Minima (W₀ s) β := (neg s hs).symm ▸ hn
  have hm₁' : Minima (W₁ s) α := (pos s hs).symm ▸ hp
  have eq₀ := hm₀.unique hm₀'
  have eq₁ := hm₁.unique hm₁'
  subst δ γ
  have active (t : S) (ht : t ∈ R) := F.unsolved _ (L.block.sub ht)
  obtain ⟨proj,_,z,hz⟩ := P.projection hs hM
  have corner (y : Joint A s) (hy : ∀ i, y i ∈ O.row X Y E K s M i) :
      (∀ i, y i ∈ M₀ i) ∧ ∀ i, y i ∈ M₁ i := by
    have mem : Sigma.mk s y ∈ O.retained X Y E K s M :=
      proj.symm ▸ (G.switch_acts _ _ _).mpr ⟨_,hy,rfl⟩
    obtain ⟨l,r⟩ := mem_inter.mp mem
    rw [e₀] at l
    rw [e₁] at r
    obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp l
    obtain ⟨u,hu,he'⟩ := (G.switch_acts _ _ _).mp r
    have eq : v = y := eq_of_heq (Sigma.mk.inj he).2
    have eq' : u = y := eq_of_heq (Sigma.mk.inj he').2
    subst v u
    exact ⟨hv,hu⟩
  refine ⟨M₀,M₁,⟨r₀.sub,pre₀,?_⟩,⟨r₁.sub,pre₁,?_⟩,?_,?_,?_⟩
  · intro x hx i d hd
    exact (test₀ x hx).transfer F.land h₀.tuple h₀.subset
      (fun t ht => active t (P.er (hB ht))) P.active same₀
      (fun t ht => (neg _ ht).trans (neg _ hs).symm) hm₀' rfl hd
  · intro x hx i d hd
    exact (test₁ x hx).transfer F.land h₁.tuple h₁.subset
      (fun t ht => active t (P.kr (hT ht))) P.active same₁
      (fun t ht => (pos _ ht).trans (pos _ hs).symm) hm₁' rfl hd
  · intro i d hd
    simpa only [Function.update_self] using (corner _ (own_corner hz hd)).1 i
  · intro i d hd
    simpa only [Function.update_self] using (corner _ (own_corner hz hd)).2 i
  have h := (P.low hs hM).2
  split at h
  · rw [ite_eq_left (by assumption)]
    exact project_eq (h.trans e₀) ⟨z,(corner z hz).1⟩
  rw [ite_eq_right (by assumption)]
  exact project_eq (h.trans e₁) ⟨z,(corner z hz).2⟩

#print axioms pieces
end Pair
end UE.Game.Phase.Switch.Offers
