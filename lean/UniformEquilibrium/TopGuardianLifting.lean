import UniformEquilibrium.TopGuardianBoundary
import UniformEquilibrium.AllocationRestriction

/-! A tested product gives all the inputs to the pending lift. In a
binary block its whole row is the restriction of one top rectangle
to the corners with targets in the witnessing member set. -/
noncomputable section
namespace UE.Game.Guardian
open Filter Topology Discounted Index Occupation Morse Finset
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}
variable {x : Mix A s}

omit [∀ s i, Nonempty (A s i)] in
theorem Contact.internal_stays (R : Contact G D.m (ceiling α η) K s M)
    (hx : x ∈ rectangle M) {i : I} {d : A s i} (hd : d ∈ M i) :
    G.Stays K (Function.update x i (Discounted.pure d)) := by
  apply R.stays
  intro j b hb
  by_cases hj : j = i
  · subst j
    rw [Function.update_self] at hb
    by_cases he : b = d
    · exact he.symm ▸ hd
    simp [Discounted.pure,he] at hb
  rw [Function.update_of_ne hj] at hb
  exact hx _ _ hb

namespace Arrival
variable (P : Arrival D η Y α K J)
include P

theorem lift_inputs (F : Phase D η c V a U n w H u W)
    (h : Completion D η V a U H W Y) (hs : s ∈ K) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (hw : w ∈ closure (Y s)) :
    G.Admits D.m α η K x ∧
    (∀ i d, ¬ G.Stays K (Function.update x i (Discounted.pure d)) →
      ∃ v, (∀ t ∉ K, v t ∈ Y t) ∧ excess G K α v x i d ≤ 0) ∧
    ∀ j, w j = D.lo η s j → ∀ d, ¬ G.Stays K (Function.update x j (Discounted.pure d)) →
      G.ordinary s D.m x j d < D.m s j := by
  have R := (P.layer F.land.small.1).contact s hs M hM
  have test := P.tests s hs M hM x hx
  have out := test.outside F.land.small.1 R.box
  refine ⟨⟨R.stays hx.1,R.scores hx.1 out⟩,?_,?_⟩
  · intro i d hn
    obtain ⟨v,hv,low⟩ := test i d (fun hd => hn (R.internal_stays hx.1 hd))
    refine ⟨v,?_,low.le⟩
    intro t ht
    by_cases solved : G.Statewise t
    · rw [(h.tuple t).1 solved,(hv t ht).1 solved]
      exact Set.mem_singleton _
    exact ((hv t ht).2 solved).1
  intro j hj d hn
  have he : α j = D.lo η s j :=
    ((P.minima s hs).lower w hw j |>.trans_eq hj).antisymm ((P.region F.land).box s hs j).1
  have hh := out j d (fun hd => hn (R.internal_stays hx.1 hd))
  unfold reference at hh
  rw [Law.sub,Law.const,← floor_iff.mpr he] at hh
  exact sub_neg.mp hh

theorem restriction (L : F.Switch R) (sub : K ⊆ R) (hs : s ∈ K) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (top : x ∈ eqSet (G.ordinary s u)) :
    ∃ N ∈ L.J s, L.Restricted s N K M := by
  have T := (P.layer F.land.small.1).contact _ hs _ hM
  have kh := sub.trans L.block.sub
  have stay := (T.stays hx.1).mono kh
  obtain ⟨N,hN,hn⟩ := ((L.fam _ (sub hs)).2.2 x top).mp
    ((F.top_iff (kh hs) top).mpr stay)
  have A := (L.fam _ (sub hs)).1 _ hN
  have inc (i) : M i ⊆ N i := fun d hd =>
    (A.safe x hn i d).mpr ((T.internal_stays hx.1 hd).mono kh)
  refine ⟨N,hN,inc,?_⟩
  intro z
  constructor
  · intro hz
    have mem : ∀ i, z i ∈ N i := fun i => inc i (hz i)
    exact ⟨mem,P.stay hs hM hz (zero_lt_one.trans_eq (A.deterministic mem).2.symm)⟩
  rintro ⟨hz,ht⟩ i
  by_contra miss
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice T.ne
  have var : 1 < (N i).card := one_lt_card.mpr
    ⟨z i,hz i,y i,inc i (hy i),fun e => miss (e.symm ▸ hy i)⟩
  have ctrl : Controls N i := fun j hj hj' => hj (A.unique j i hj' var)
  have eq := ctrl.corner (a := y) (fun j => inc j (hy j)) hz
  obtain ⟨t,hn',hp⟩ := P.exits _ hs _ hM y hy i (z i) miss
  rw [← eq] at hp
  exact hn' ((Law.mass_one_unique _ (A.deterministic hz).2 hp).symm ▸ ht)

#print axioms restriction
end Arrival
end UE.Game.Guardian
