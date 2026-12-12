import UniformEquilibrium.TopGuardianCertificate

/-! A weak witness at interior exterior labels still gives a strict
minmax test. At any allowed product, every other tight player is
protected against a unilateral change. -/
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

def Weak (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → ∃ u, Exterior D η U C u ∧ excess G C α u x i d ≤ 0

namespace Network
variable (N : Network G C J)
include N

theorem escape (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (i : I) (d : A s i) (hd : d ∉ M i) :
    ¬ G.Stays C (Function.update x i (Discounted.pure d)) := by
  obtain ⟨a,ha⟩ := (joint x).some_mass
  obtain ⟨t,ht,ht'⟩ := N.exits s hs M hM a (fun j => hx _ _ (action_of_pos ha j)) i d hd
  intro h
  refine ht (h _ (reachable ?_ ht'))
  apply prod_pos
  intro j _
  by_cases hj : j = i
  · subst j
    simp [Discounted.pure]
  rw [Function.update_of_ne hj,Function.update_of_ne hj]
  exact action_of_pos ha j

theorem minimal (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (stay : G.Stays C x) (i : I) (d : A s i) (hd : d ∉ M i) :
    ∃ (z : Joint A s) (q : ℝ) (ρ : Law S), z i = d ∧ G.MinimalExit C x z {i} q ρ := by
  obtain ⟨a,_⟩ := (joint x).some_mass
  let z := Function.update a i d
  have he : ¬ G.Stays C (force x z {i}) := by
    rw [force_one,show z i = d from Function.update_self _ _ _]
    exact N.escape hs hM hx i d hd
  obtain ⟨K,hK,q,ρ,h⟩ := stay.minimal he
  have eq : K = {i} := eq_of_subset_of_card_le hK
    (by rw [card_singleton]; exact card_pos.mpr h.active)
  exact ⟨z,q,ρ,Function.update_self _ _ _,eq ▸ h⟩

theorem outside (he : 0 < η) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (h : Weak D η U α C s M x) : Outside G D.m (ceiling α η) s M x := by
  intro i d hd
  obtain ⟨u,hu,low⟩ := h i d hd
  let p := transition G (Function.update x i (Discounted.pure d))
  let F (t : S) := (if t ∈ C then 0 else u t i - α i) - (D.m t i - ceiling α η i)
  have nonneg (t : S) : 0 ≤ F t := by
    by_cases ht : t ∈ C
    · simpa [F,ht] using box t ht i
    simp only [F,ht,↓reduceIte,ceiling]
    linarith only [hu.lower he ht i]
  have pos : 0 < p.mean F := by
    by_contra! hle
    apply N.escape hs hM hx i d hd
    intro t ht
    by_contra hn
    have eq := p.at_ceiling (f := fun t => -F t) (a := 0)
      (by simpa only [Law.mean,mul_neg,sum_neg_distrib,neg_nonneg] using hle)
      (fun z _ => neg_nonpos.mpr (nonneg z)) t ht
    simp only [F,hn,↓reduceIte,ceiling] at eq
    linarith only [eq,hu.lower he hn i]
  unfold F at pos
  rw [Law.sub,Law.sub,Law.const] at pos
  unfold reference play
  rw [Law.sub,Law.const,← transition_mean]
  change p.mean _ - ceiling α η i < 0
  change p.mean (fun t => if t ∈ C then 0 else u t i - α i) ≤ 0 at low
  linarith only [pos,low]

end Network

theorem Allowed.protect [∀ s i, Nonempty (A s i)] (hm : Converges G m)
    (R : Contact G m c C s M) (hx : Allowed G m c s M x) (ho : Outside G m c s M x)
    {j : I} (ht : m s j = c j) (i : I) (hi : i ≠ j) (d : A s i) :
    0 ≤ (play i x d).mean (reference G m c s j) := by
  by_cases hv : 1 < (M j).card
  · exact hx.2 _ hv ht i hi d
  obtain ⟨b,hb⟩ := (x j).some_mass
  have single {a} (ha : a ∈ M j) : a = b :=
    by_contra fun hn => hv (one_lt_card.mpr ⟨_,ha,_,hx.1 j _ hb,hn⟩)
  have fix : x j = Discounted.pure b := by
    apply mass_injective
    funext a
    have eq : (x j).mean (fun d => if d = a then 1 else 0) = (if b = a then 1 else 0) := by
      refine ((x j).congr_support (g := fun _ => if b = a then 1 else 0) ?_).trans
        ((x j).const _)
      intro d hd
      rw [single (hx.1 _ _ hd)]
    simpa [Law.mean,Discounted.pure,eq_comm] using eq
  have low : (joint x).mean (reference G m c s j) ≤ 0 := by
    unfold reference
    rw [Law.sub,Law.const,← transition_mean]
    exact sub_nonpos.mpr (((transition G x).mono_support fun t ht =>
      R.box t (R.stays hx.1 t ht) j).trans (Law.const _ _).le)
  exact one_change b x _ (guaranteed hm ht) fix
    (fun z hz => ho _ _ (fun h => hz (single h))) low i hi d

#print axioms Allowed.protect
#print axioms Network.outside
end UE.Game.Guardian
