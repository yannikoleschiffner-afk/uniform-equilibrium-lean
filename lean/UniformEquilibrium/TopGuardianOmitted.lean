import UniformEquilibrium.TopGuardianExtend

/-! A freshly omitted controller action leads, with probability one,
to a former member whose lower face is strictly below the retained
one. Its upper component supplies a new strict witness. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}
variable {i : I} {d : A s i}

theorem exterior_at (land : Landscape D η c V) (tw : D.Tuple η V b W)
    (ht : ¬ G.Statewise t) {z : I → ℝ} (hz : z ∈ W t) (hz' : z ∈ interior (D.box η t)) :
    ∃ u, Exterior D η W B u ∧ u t = z := by
  have ex (v : S) : ∃ w, (G.Statewise v → w = D.v v) ∧
      (¬ G.Statewise v → w ∈ W v ∧ w ∈ interior (D.box η v)) := by
    by_cases h : G.Statewise v
    · exact ⟨_,fun _ => rfl,fun hn => (hn h).elim⟩
    obtain ⟨y,hy⟩ := part_nonempty ((tw v).2 h)
    obtain ⟨w,hw,_,hw'⟩ := land.interior_label ((tw v).2 h) (subset_closure hy) Filter.univ_mem
    exact ⟨_,fun hs => (h hs).elim,fun _ => ⟨hw,hw'⟩⟩
  choose v hv using ex
  refine ⟨fun p => if p = t then z else v p,?_,by simp⟩
  intro p _
  by_cases he : p = t
  · subst p
    simp only [↓reduceIte]
    exact ⟨fun h => (ht h).elim,fun _ => ⟨hz,hz'⟩⟩
  simp only [he,↓reduceIte]
  exact hv p

theorem floor_iff : D.m s i = ceiling α η i ↔ α i = D.lo η s i := by
  unfold ceiling Data.lo
  constructor <;> intro h <;> linarith only [h]

variable [∀ s i, Nonempty (A s i)]
theorem Arrival.omitted (P : Arrival D η U α C J) (land : Landscape D η c V)
    (tu : LowerSets D η V a U α C) (tw : D.Tuple η V b W) (hab : a < b) (sub : U ≤ W)
    (pr : Pruned G D.m (ceiling α η) C J B H) (hs : s ∈ B) (hM : M ∈ J s)
    (keep : ∀ j, α j = D.lo η s j → β j = D.lo η s j)
    (hx : x ∈ rectangle M) (hd : d ∈ M i) (hn : d ∉ cut G D.m (ceiling α η) s M i) :
    ∃ u, Exterior D η W B u ∧ excess G B β u x i d < 0 := by
  have L := P.layer land.small.1
  have R := L.contact _ (pr.sub hs) _ hM
  have hm := D.floors.converges D.caps
  have ctrl := R.omitting_owner hm hd hn
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨he,t,hc,hout,ht,hl⟩ := pr.omission P.toNetwork L hm hs hM hz hd hn
  have heq : β i = α i := (keep i (floor_iff.mp he)).trans (floor_iff.mp he).symm
  obtain ⟨w,hw,hwi⟩ := (P.minima t hc).attain i
  have act := P.active t hc
  have h' := (tw t).2 act
  have hw' : w ∈ W t := part_mem_of_closure h'
    (through_below hab (tu.height t hc hw)) (closure_mono (sub t) hw)
  have hlo : D.lo η t i < w i := by
    unfold Data.lo
    unfold ceiling at hl
    linarith only [hwi,hl]
  obtain ⟨v,hv,low,hv'⟩ := land.decrease_label h' hw' hlo
  obtain ⟨u,hu,eq⟩ := exterior_at (B := B) land tw act hv hv'
  refine ⟨u,hu,?_⟩
  let f (t : S) := if t ∈ B then 0 else u t i - β i
  have hm' : (G.move s (Function.update z i d)).mean f = f t := by
    refine (Law.congr_support _ (g := fun _ => f t) ?_).trans (Law.const _ _)
    intro q hq
    rw [Law.mass_one_unique _ ht hq]
  change (transition G (Function.update x i (Discounted.pure d))).mean f < 0
  rw [transition_mean]
  change (play i x d).mean (fun a => (G.move s a).mean f) < 0
  rw [← ctrl.baseline_eq hz hx,at_corner,hm']
  unfold f
  rw [ite_eq_right hout,eq,heq,← hwi]
  exact sub_neg.mpr low

#print axioms Arrival.omitted
end UE.Game.Guardian
