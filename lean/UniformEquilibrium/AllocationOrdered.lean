import UniformEquilibrium.AllocationLower

/-! A varying controller separates the two branches at every target.
An omitted corner requires a strict witness below the controller floor,
so all targets of the better color are retained. -/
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

variable (L : F.Switch R) {y : Joint A s}

theorem excludes (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i) :
    ∀ z ∈ below (V (G.destination ⟨s,y⟩)) (D.lo η (G.destination ⟨s,y⟩))
      (G.high (G.destination ⟨s,y⟩)) a, z k ≠ w k := by
  obtain ⟨d,hd,d',hd',ne⟩ := Finset.one_lt_card.mp hk
  have he : ∃ b ∈ M k, b ≠ y k := by
    by_cases h : d = y k
    · exact ⟨_,hd',h ▸ ne.symm⟩
    exact ⟨_,hd,h⟩
  obtain ⟨b,hb,hb'⟩ := he
  have r := (L.fam s hs).1 _ hm
  obtain ⟨ht,ht'⟩ := r.deterministic ha
  exact L.block.excludes hs r.play ha hb hb' ht ht'

theorem ordered (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i) (hp : L.pos (G.destination ⟨s,y⟩) = L.pos s)
    (hn : L.neg (G.destination ⟨s,y⟩) = L.neg s)
    (hα : Minima (L.pos s) α) (hβ : Minima (L.neg s) β) :
    D.lo η s k < w k ∧ (0 < L.e k → α k = w k ∧ β k < w k) ∧
      (L.e k < 0 → β k = w k ∧ α k < w k) := by
  have r := (L.fam s hs).1 _ hm
  have p := L.poles _ (r.deterministic ha).1
  rw [hp,hn] at p
  have hfree : k ∈ free (D.lo η s) (G.high s) w :=
    by_contra fun h => (r.varies k hk) ((L.down s hs).tangent _ h)
  refine ⟨(mem_free.mp hfree).1,fun h => ?_,fun h => ?_⟩
  · obtain ⟨ha',hb',_⟩ := p.separate_minima h (L.excludes hs hm hk ha) hα hβ
    exact ⟨ha',hb'⟩
  obtain ⟨hb',ha',_⟩ := p.flip.separate_minima
    (show 0 < (-L.e) k from neg_pos.mpr h) (L.excludes hs hm hk ha) hβ hα
  exact ⟨hb',ha'⟩

theorem better (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card) :
    (G.switchRow s L.e M).highOne = true ↔ 0 < L.e k := by
  rw [G.switch_high]
  refine ⟨?_,fun h => ⟨k,hk,h⟩⟩
  rintro ⟨i,hi,he⟩
  obtain rfl := ((L.fam s hs).1 _ hm).unique i k hi hk
  exact he

theorem higher (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i)
    (hb : G.destination ⟨s,y⟩ ∈ X ↔ (G.switchRow s L.e M).highOne = true) :
    ∀ z ∈ L.side X (G.destination ⟨s,y⟩), w k < z k := by
  have r := (L.fam s hs).1 _ hm
  have p := L.poles _ (r.deterministic ha).1
  rw [L.better hs hm hk] at hb
  unfold side
  split
  · exact (p.separate (hb.mp ‹_›) (L.excludes hs hm hk ha)).1
  next h =>
    have ne := lt_of_le_of_ne (le_of_not_gt (mt hb.mpr h)) (r.varies k hk)
    exact (p.flip.separate (show 0 < (-L.e) k from neg_pos.mpr ne) (L.excludes hs hm hk ha)).1


variable {L : F.Switch R}
variable {A' : Finset (Σ t, Joint A t)}

theorem Lower.witness (h : L.Lower s X K M A') (kr : K ⊆ R) (hm : M ∈ L.J s) :
    (G.switchRow s L.e M).Witness X K A' := by
  obtain ⟨C,ck,sc,Y,D',α,hy,hD,rfl,_,hα,⟨x,hx⟩,test⟩ := h
  have hs := kr (ck sc)
  have r := (L.fam s hs).1 _ hm
  obtain ⟨b,hb⟩ := (joint x).some_mass
  have hmb : ∀ i, b i ∈ D' i := fun i => hx.1 i _ (supported_coord hb i)
  have hmx : x ∈ rectangle M := fun i d hd => hD.sub i (hx.1 i d hd)
  have hw : w ∈ closure (Y s) := by
    rw [hy.chose hs]
    unfold side
    split
    · exact (L.poles _ hs).plus_closure
    exact (L.poles _ hs).minus_closure
  refine ⟨⟨⟨s,b⟩,(G.switch_acts _ _ _).mpr ⟨b,hmb,rfl⟩⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact (G.switch_acts _ _ _).mpr ⟨y,(hD.corners y |>.mp hmy).1,rfl⟩
  · intro p hp
    obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact ck (hD.corners y |>.mp hmy).2
  intro p hp hh
  obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
  refine (G.switch_acts _ _ _).mpr ⟨y,?_,rfl⟩
  by_contra hn
  have hout : G.destination ⟨s,y⟩ ∉ C := fun h => hn ((hD.corners y).mpr ⟨hmy,h⟩)
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hv := Finset.one_lt_card.mpr
    ⟨y k,hmy k,b k,hD.sub k (hmb k),fun he => hk (he.symm ▸ hmb k)⟩
  obtain ⟨u,hu,low⟩ := test x hx k (y k) hk
  let v (t : S) (_ : I) := if t ∈ C then 0 else u t k - α k
  have he : excess G C α u x k (y k) = v (G.destination ⟨s,y⟩) k := by
    rw [excess,transition_mean]
    exact r.corner_score hmx hv hmy v
  rw [he] at low
  simp only [v,hout,↓reduceIte] at low
  have ht := (r.deterministic hmy).1
  have hmem := ((hu _ hout).2 (F.unsolved _ (L.block.sub ht))).1
  rw [hy.chose ht] at hmem
  exact (L.higher hs hm hv hmy hh _ hmem).not_ge ((sub_neg.mp low).le.trans (hα.lower _ hw k))

#print axioms Lower.witness
#print axioms ordered
#print axioms higher
end Phase.Switch
end UE.Game
