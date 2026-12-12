import UniformEquilibrium.AllocationPool
import UniformEquilibrium.IndexSaddleCount

/-! Exact restriction of a top rectangle to targets in the witnessing
member set. Its outside deviations have strictly positive exit risk,
as needed for the local saddle computation. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} 
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K : Finset S}
variable {M M' : ∀ i, Finset (A s i)} {C : Finset S} {k : I}
variable {α β : I → ℝ} {D' : ∀ i, Finset (A s i)}
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

variable (L : F.Switch R)

def hits (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S) : Prop :=
  ∃ y : Joint A s, (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C

def restrict (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S)
    (i : I) := (M i).filter fun d =>
  ∃ y : Joint A s, (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C ∧ y i = d

theorem restricted (hs : s ∈ R) (hm : M ∈ L.J s) (hit : L.hits s M C) :
    L.Restricted s M C (L.restrict s M C) := by
  refine ⟨fun _ => Finset.filter_subset _ _,fun y => ?_⟩
  constructor
  · intro hy
    have mem (i) := (Finset.mem_filter.mp (hy i)).1
    refine ⟨mem,?_⟩
    by_cases h : ∃ k, 1 < (M k).card
    · obtain ⟨k,hk⟩ := h
      obtain ⟨z,hz,ht,hk'⟩ := (Finset.mem_filter.mp (hy k)).2
      have eq : z = y := by
        funext i
        by_cases hi : i = k
        · subst i; exact hk'
        exact by_contra fun hn => hi (((L.fam _ hs).1 _ hm).unique i k
          (Finset.one_lt_card.mpr ⟨_,hz i,_,mem i,hn⟩) hk)
      exact eq ▸ ht
    obtain ⟨z,hz,ht⟩ := hit
    have eq : z = y := funext fun i => by_contra fun hn =>
      h ⟨i,Finset.one_lt_card.mpr ⟨_,hz i,_,mem i,hn⟩⟩
    exact eq ▸ ht
  rintro ⟨hy,ht⟩ i
  exact Finset.mem_filter.mpr ⟨hy i,y,hy,ht,rfl⟩

theorem restrict_stays (hs : s ∈ R) (hm : M ∈ L.J s) {x : Mix A s}
    (hx : x ∈ rectangle M) (h : G.Stays C x) :
    L.hits s M C ∧ x ∈ rectangle (L.restrict s M C) := by
  have aux (y : Joint A s) (hy : 0 < (joint x).mass y) :
      (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C := by
    have mem := fun i => hx _ _ (supported_coord hy i)
    exact ⟨mem,h _ (reachable hy (zero_lt_one.trans_eq
      (((L.fam _ hs).1 _ hm).deterministic mem).2.symm))⟩
  obtain ⟨y,hy⟩ := (joint x).some_mass
  refine ⟨⟨y,aux y hy⟩,fun i d hd => ?_⟩
  let z := Function.update y i d
  have hz : 0 < (joint x).mass z := by
    apply Finset.prod_pos
    intro j _
    by_cases hj : j = i
    · subst j; simpa [z] using hd
    simpa [z,hj] using supported_coord hy j
  exact Finset.mem_filter.mpr ⟨hx i d hd,z,(aux z hz).1,(aux z hz).2,Function.update_self _ _ _⟩

variable {L}
theorem Restricted.wall (h : L.Restricted s M C D') (hs : s ∈ R)
    (hm : M ∈ L.J s) (ch : C ⊆ H) : Saddle.Wall G C s D' := by
  have r := (L.fam _ hs).1 _ hm
  refine ⟨fun i j hi hj => r.unique i j (hi.trans_le (Finset.card_le_card (h.sub i)))
    (hj.trans_le (Finset.card_le_card (h.sub j))),?_,?_⟩
  · intro y hy t ht
    obtain ⟨hmy,hc⟩ := (h.corners y).mp hy
    exact (Law.mass_one_unique _ (r.deterministic hmy).2 ht).symm ▸ hc
  intro y hy i d hd
  have hmy := (h.corners y).mp hy |>.1
  by_cases hm' : d ∈ M i
  · have hh : ∀ j, Function.update y i d j ∈ M j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hm'
      simpa [hj] using hmy j
    refine ⟨_,fun ht => hd ?_,zero_lt_one.trans_eq (r.deterministic hh).2.symm⟩
    simpa using ((h.corners _).mpr ⟨hh,ht⟩ i)
  have no := mt (r.safe _ (pure_mem hmy) i d).mpr hm'
  unfold Stays at no
  push Not at no
  obtain ⟨t,ht,hn⟩ := no
  refine ⟨t,fun hc => hn (ch hc),?_⟩
  let v : Mix A s := Function.update (fun j => Discounted.pure (y j)) i (Discounted.pure d)
  let z := Function.update y i d
  have he : (joint v).mass z = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [v,z,Discounted.pure]
    simp [v,z,hj,Discounted.pure]
  have eq : (transition G v).mass t = (G.move s z).mass t := by
    refine ((joint v).congr_support (g := fun _ => (G.move s z).mass t) ?_).trans (Law.const _ _)
    intro a ha
    rw [Law.mass_one_unique _ he ha]
  exact ht.trans_eq eq

theorem Restricted.unique (h : L.Restricted s M C D')
    (ne : ∀ i, (D' i).Nonempty) : D' = L.restrict s M C := by
  funext i
  ext d
  constructor
  · intro hd
    choose y hy using ne
    have hz : ∀ j, Function.update y i d j ∈ D' j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hd
      simpa [hj] using hy j
    obtain ⟨hm,ht⟩ := (h.corners _).mp hz
    exact Finset.mem_filter.mpr ⟨h.sub _ hd,_,hm,ht,Function.update_self _ _ _⟩
  intro hd
  obtain ⟨z,hz,ht,rfl⟩ := (Finset.mem_filter.mp hd).2
  exact (h.corners z).mpr ⟨hz,ht⟩ i

#print axioms Restricted.wall
end Phase.Switch
end UE.Game
