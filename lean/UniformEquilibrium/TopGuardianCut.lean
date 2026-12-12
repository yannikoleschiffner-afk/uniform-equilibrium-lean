import UniformEquilibrium.TopGuardianOther
import UniformEquilibrium.Rectangles

/-! Local pruning at simultaneous contacts. An internal action survives if,
whenever its owner is tight, every corner containing that action preserves
the owner's tight coordinate. Every noncontroller action survives. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s} {k : I}

def tight (m : S → I → ℝ) (c : I → ℝ) (s : S) := univ.filter (fun i => m s i = c i)

def Controls (M : ∀ i, Finset (A s i)) (k : I) := ∀ j, j ≠ k → ¬ 1 < (M j).card

def cut (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S) (M : ∀ i, Finset (A s i))
    (i : I) : Finset (A s i) :=
  (M i).filter fun d => m s i = c i →
    ∀ a : Joint A s, (∀ j, a j ∈ M j) → a i = d → reference G m c s i a = 0

def Outside (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S)
    (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → (play i x d).mean (reference G m c s i) < 0

structure Contact (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) : Prop where
  box : ∀ t ∈ C, ∀ i, m t i ≤ c i
  unique : ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  stay : ∀ z : Joint A s, (∀ i, z i ∈ M i) → ∀ t, 0 < (G.move s z).mass t → t ∈ C
  tested : ∃ x ∈ rectangle M, Outside G m c s M x

section
omit [Fintype S] [Fintype I]

omit [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem Controls.single (h : Controls M k) (j : I) (hj : j ≠ k)
    {d b : A s j} (hd : d ∈ M j) (hb : b ∈ M j) : d = b :=
  by_contra fun ne => h j hj (one_lt_card.mpr ⟨_,hd,_,hb,ne⟩)

omit [∀ s i, Fintype (A s i)] in
theorem Controls.corner (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    {b : Joint A s} (hb : ∀ i, b i ∈ M i) :
    b = Function.update a k (b k) := by
  funext j
  by_cases hj : j = k
  · subst j
    rw [Function.update_self]
  rw [Function.update_of_ne hj,h.single j hj (hb _) (ha _)]

theorem Controls.baseline_eq (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (hx : x ∈ rectangle M) : baseline a k x = x := by
  funext j
  by_cases hj : j = k
  · subst j
    rw [baseline_own]
  rw [baseline_other _ _ _ _ hj]
  apply mass_injective
  funext d
  have eq : (x j).mean (fun b => if b = d then 1 else 0) =
      (if a j = d then 1 else 0) := by
    refine ((x j).congr_support (g := fun _ => if a j = d then 1 else 0) ?_).trans
      ((x j).const _)
    intro b hb
    rw [h.single j hj (hx j b hb) (ha _)]
  simpa [Law.mean,Discounted.pure,eq_comm] using eq.symm

omit [∀ s i, Fintype (A s i)] in
theorem own_corner (ha : ∀ i, a i ∈ M i) {d : A s k} (hd : d ∈ M k) :
    ∀ i, Function.update a k d i ∈ M i := by
  intro i
  by_cases hi : i = k
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne hi]
  exact ha i

end

namespace Contact
variable (R : Contact G m c C s M)
include R

theorem ne (i : I) : (M i).Nonempty := by
  obtain ⟨y,hy,_⟩ := R.tested
  obtain ⟨d,hd⟩ := (y i).some_mass
  exact ⟨d,hy i d hd⟩

theorem controller (i : I) : ∃ k, Controls M k := by
  by_cases h : ∃ k, 1 < (M k).card
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,fun j hj h' => hj (R.unique _ _ h' hk)⟩
  exact ⟨i,fun j _ h' => h ⟨j,h'⟩⟩

theorem low (ha : ∀ i, a i ∈ M i) (j : I) : reference G m c s j a ≤ 0 :=
  sub_nonpos.mpr (((G.move s a).mono_support fun t ht =>
    R.box t (R.stay a ha t ht) j).trans (Law.const _ _).le)

theorem excluded (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (d : A s k) (hd : d ∉ M k) : reference G m c s k (Function.update a k d) < 0 := by
  obtain ⟨x,hx,ht⟩ := R.tested
  rw [← at_corner a k x d (reference G m c s k),h.baseline_eq ha hx]
  exact ht _ _ hd

variable [∀ s i, Nonempty (A s i)]

theorem noncontroller (hm : Converges G m) (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (j : I) (hj : j ≠ k) (ht : m s j = c j) :
    reference G m c s j a = 0 := by
  obtain ⟨x,hx,hx'⟩ := R.tested
  have hh := noncontroller_contact hm a k j hj ht (M k)
    (fun _ hd => R.low (own_corner ha hd) j) x (hx k) (by
      intro d hd
      rw [h.baseline_eq ha hx]
      exact hx' j d (fun hd' => hd (h.single _ hj hd' (ha j))))
  simpa only [Function.update_eq_self] using hh.2 (a k) (ha k)

theorem full (hm : Converges G m) (h : Controls M k) (j : I) (hj : j ≠ k) :
    cut G m c s M j = M j := by
  refine filter_true_of_mem fun d _ ht a ha _ => R.noncontroller hm h ha j hj ht

theorem retained (hm : Converges G m) (i : I) : (cut G m c s M i).Nonempty := by
  obtain ⟨k,h⟩ := R.controller i
  by_cases hi : i = k
  · subst i
    by_cases ht : m s k = c k
    · obtain ⟨x,hx,out⟩ := R.tested
      obtain ⟨d,hd⟩ := guaranteed hm ht x
      have hin : d ∈ M k := by_contra fun hn => hd.not_gt (out _ _ hn)
      refine ⟨d,mem_filter.mpr ⟨hin,?_⟩⟩
      intro _ a ha he
      rw [← h.baseline_eq ha hx,at_corner,← he,Function.update_eq_self] at hd
      exact (R.low ha k).antisymm hd
    obtain ⟨d,hd⟩ := R.ne k
    exact ⟨d,mem_filter.mpr ⟨hd,fun h => (ht h).elim⟩⟩
  rw [R.full hm h i hi]
  exact R.ne i

omit [∀ s i, Nonempty (A s i)] in
theorem omitted (h : Controls M k) (ha : ∀ i, a i ∈ M i) (d : A s k) (hd : d ∈ M k)
    (hn : d ∉ cut G m c s M k) :
    m s k = c k ∧ reference G m c s k (Function.update a k d) < 0 := by
  simp only [cut,mem_filter,hd,true_and] at hn
  push Not at hn
  obtain ⟨eq,b,hb,he,ne⟩ := hn
  have hh : b = Function.update a k d := (h.corner ha hb).trans (by rw [he])
  rw [hh] at ne
  exact ⟨eq,(R.low (own_corner ha hd) _).lt_of_ne ne⟩

theorem protect (hm : Converges G m) (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (ht : m s k = c k) :
    ∃ x ∈ rectangle (cut G m c s M), Protect a k x (reference G m c s k) 0 := by
  have keep (d) (hd : d ∈ cut G m c s M k) :
      reference G m c s k (Function.update a k d) = 0 :=
    (mem_filter.mp hd).2 ht _ (own_corner ha (mem_filter.mp hd).1) (Function.update_self _ _ _)
  have exc (d) (hd : d ∉ cut G m c s M k) :
      reference G m c s k (Function.update a k d) < 0 := by
    by_cases h' : d ∈ M k
    · exact (R.omitted h ha d h' hd).2
    exact R.excluded h ha d h'
  obtain ⟨x,hi,hp⟩ := controller_contact hm a k ht _ keep exc
  refine ⟨baseline a k x,?_,?_⟩
  · intro j d hd
    by_cases hj : j = k
    · subst j
      rw [baseline_own] at hd
      exact hi _ hd
    rw [R.full hm h j hj]
    rw [baseline_other _ _ _ _ hj] at hd
    by_cases he : d = a j
    · exact he.symm ▸ ha j
    simp [Discounted.pure,he] at hd
  intro j hj d
  simp only [baseline,Function.update_self] at *
  exact hp j hj d

#print axioms retained
#print axioms protect
end Contact
end UE.Game.Guardian
