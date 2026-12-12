import UniformEquilibrium.TopGuardianArrival

/-! A cut retains the old protective tests even when the controller
becomes a singleton. An omitted action exits the new class with
certainty and reaches a strictly lower floor. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}
variable {M : ∀ i, Finset (A s i)} {x y : Mix A s} {a : Joint A s}
variable {J : Menu A} {H : Finset I} {k : I} {d : A s k}

theorem cut_card (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (s : S) (M : ∀ i, Finset (A s i)) (i : I) :
    (cut G m c s M i).card ≤ (M i).card := card_le_card (filter_subset _ _)

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem narrow (hv : ∀ j, ¬ 1 < (M j).card) (hx : x ∈ rectangle M)
    (hy : y ∈ rectangle M) : x = y := by
  funext j
  obtain ⟨b,hb⟩ := (x j).some_mass
  have eq (z : Mix A s) (hz : z ∈ rectangle M) : z j = Discounted.pure b := by
    apply mass_injective
    funext a
    have hh : (z j).mean (fun d => if d = a then 1 else 0) = (if b = a then 1 else 0) := by
      refine ((z j).congr_support (g := fun _ => if b = a then 1 else 0) ?_).trans
        ((z j).const _)
      intro d hd
      have he : d = b := by_contra fun hn =>
        hv j (one_lt_card.mpr ⟨_,hz j _ hd,_,hx j _ hb,hn⟩)
      rw [he]
    simpa [Law.mean,Discounted.pure,eq_comm] using hh
  exact (eq x hx).trans (eq y hy).symm

variable [∀ s i, Nonempty (A s i)]
namespace Contact
variable (R : Contact G m c C s M)
include R

theorem omitting_owner (hm : Converges G m) (hd : d ∈ M k)
    (hn : d ∉ cut G m c s M k) : Controls M k := by
  intro j hj hv
  have ctrl : Controls M j := fun i hi hi' => hi (R.unique i j hi' hv)
  rw [R.full hm ctrl k (Ne.symm hj)] at hn
  exact hn hd

theorem kept_test (hm : Converges G m) : ∃ x, Allowed G m c s (cut G m c s M) x := by
  by_cases h : ∃ k, 1 < (cut G m c s M k).card ∧ m s k = c k
  · obtain ⟨k,hk,hc⟩ := h
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
    have size (i) := cut_card G m c s M i
    have ctrl : Controls M k := fun j hj hv =>
      hj (R.unique _ _ hv (hk.trans_le (size k)))
    obtain ⟨x,hx,hp⟩ := R.protect hm ctrl ha hc
    refine ⟨x,hx,?_⟩
    intro l hl _ i hi d
    have eq := R.unique l k (hl.trans_le (size l)) (hk.trans_le (size k))
    subst l
    simpa only [neg_zero,ctrl.baseline_eq ha (cut_sub hx)] using hp i hi d
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (R.retained hm)
  exact ⟨_,pure_mem ha,fun k hv ht => (h ⟨k,hv,ht⟩).elim⟩

theorem old_test (hm : Converges G m) (hx : Allowed G m c s (cut G m c s M) x) :
    Allowed G m c s M x := by
  refine ⟨cut_sub hx.1,?_⟩
  intro k hk ht i hi d
  by_cases hv : 1 < (cut G m c s M k).card
  · exact hx.2 k hv ht i hi d
  have ctrl : Controls M k := fun j hj h => hj (R.unique _ _ h hk)
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨y,hy,hp⟩ := R.protect hm ctrl ha ht
  have eq : x = y := narrow (fun j hj => by
    by_cases h : j = k
    · exact hv (h ▸ hj)
    exact ctrl j h (hj.trans_le (cut_card _ _ _ _ _ _))) hx.1 hy
  subst y
  simpa only [neg_zero,ctrl.baseline_eq ha (cut_sub hx.1)] using hp i hi d

end Contact

namespace Pruned
variable (P : Pruned G m c C J B H) (N : Network G C J) (L : Layer G m c C J)
include P N L

theorem omission (hm : Converges G m) (hs : s ∈ B) (hM : M ∈ J s)
    (ha : ∀ i, a i ∈ M i) (hd : d ∈ M k) (hn : d ∉ cut G m c s M k) :
    m s k = c k ∧ ∃ t ∈ C, t ∉ B ∧ (G.move s (Function.update a k d)).mass t = 1 ∧ m t k < c k := by
  have R := L.contact _ (P.sub hs) M hM
  obtain ⟨ht,hl⟩ := R.omitted (R.omitting_owner hm hd hn) ha d hd hn
  obtain ⟨t,hc,he⟩ := N.targets _ (P.sub hs) _ hM _ (own_corner ha hd)
  have low : m t k < c k := by
    have eq : (G.move s (Function.update a k d)).mean (fun z => m z k) = m t k := by
      refine (Law.congr_support _ (g := fun _ => m t k) ?_).trans (Law.const _ _)
      intro z hz
      rw [Law.mass_one_unique _ he hz]
    exact eq ▸ sub_neg.mp hl
  refine ⟨ht,t,hc,?_,he,low⟩
  intro htb
  have hh : k ∈ tight m c s := mem_filter.mpr ⟨mem_univ _,ht⟩
  rw [P.common _ hs,← P.common _ htb] at hh
  exact low.ne (mem_filter.mp hh).2

theorem network (hm : Converges G m) : Network G B (trim G m c J) := by
  refine ⟨P.ne,fun _ hs => N.active _ (P.sub hs),P.rows,P.separate,?_,?_,?_,P.connect⟩
  · intro s hs M hM i j hi hj
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
    exact N.unique _ (P.sub hs) _ hT i j (hi.trans_le (cut_card _ _ _ _ _ _))
      (hj.trans_le (cut_card _ _ _ _ _ _))
  · intro s hs M hM a ha
    obtain ⟨T,hT,eq⟩ := mem_image.mp hM
    subst M
    obtain ⟨t,_,he⟩ := N.targets _ (P.sub hs) _ hT a (fun i => (mem_filter.mp (ha i)).1)
    exact ⟨t,P.stay _ hs t ⟨_,hM,a,ha,zero_lt_one.trans_eq he.symm⟩,he⟩
  intro s hs M hM a ha i d hd
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
  have ha' (j) : a j ∈ T j := (mem_filter.mp (ha j)).1
  by_cases hin : d ∈ T i
  · obtain ⟨_,t,_,hn,he,_⟩ := P.omission N L hm hs hT ha' hin hd
    exact ⟨t,hn,zero_lt_one.trans_eq he.symm⟩
  obtain ⟨t,hn,ht⟩ := N.exits _ (P.sub hs) _ hT a ha' i d hin
  exact ⟨t,fun h => hn (P.sub h),ht⟩

#print axioms network
end Pruned
end UE.Game.Guardian
