import UniformEquilibrium.TopGuardianPrune
import UniformEquilibrium.Coalition

/-! Communication is tested at all retained corners, even if a given
protecting distribution assigns some of them zero probability. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α : I → ℝ}

def ceiling (α : I → ℝ) (η : ℝ) (i : I) := α i + η

theorem Contact.stays (R : Contact G m c C s M) (hx : x ∈ rectangle M) :
    G.Stays C x := by
  intro t ht
  by_contra hn
  change 0 < (joint x).mean _ at ht
  exact ht.not_ge (((joint x).mono_support (g := fun _ => 0) fun z hz =>
    le_of_not_gt fun h => hn (R.stay z (fun i => hx _ _ (action_of_pos hz i)) t h)).trans
      ((joint x).const _).le)

theorem Contact.scores (R : Contact G m c C s M) (hx : x ∈ rectangle M)
    (ht : Outside G m c s M x) (i : I) (d : A s i) : G.ordinary s m x i d ≤ c i := by
  by_cases hd : d ∈ M i
  · have hs : Function.update x i (Discounted.pure d) ∈ rectangle M := by
      intro j b hb
      by_cases hj : j = i
      · subst j
        rw [Function.update_self] at hb
        by_cases he : b = d
        · exact he.symm ▸ hd
        simp [Discounted.pure,he] at hb
      rw [Function.update_of_ne hj] at hb
      exact hx j _ hb
    have le := (transition G (Function.update x i (Discounted.pure d))).mono_support
      (fun t hp => R.box t (R.stays hs t hp) i)
    rw [transition_mean,Law.const] at le
    exact le
  have hh := ht i d hd
  unfold reference at hh
  rw [Law.sub,Law.const] at hh
  exact (sub_neg.mp hh).le

theorem Contact.edge (R : Contact G m (ceiling α η) C s M) (he : 0 < η) (hs : s ∈ C)
    (ha : ∀ i, a i ∈ M i) (ht : 0 < (G.move s a).mass t) :
    G.Edge m α (3*η) C s t := by
  obtain ⟨x,hx,out⟩ := R.tested
  have ev : ∀ᶠ n in atTop, ∀ i d, G.ordinary s m (tremble x a univ n) i d ≤ α i + 3*η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have h := (continuous_play_mean i (fun z : Joint A s =>
      (G.move s z).mean (fun u => m u i)) d).continuousAt.tendsto.comp
      (tremble_limit x a univ)
    have hi := R.scores hx out i d
    unfold ceiling at hi
    exact h.eventually (ge_mem_nhds (show G.ordinary s m x i d < α i + 3*η by linarith))
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨hs,tremble x a univ n,⟨R.stays ?_,hn⟩,reachable ?_ ht⟩
  · intro j d hd
    rcases tremble_support _ _ _ _ j d hd with hp | ⟨_,rfl⟩
    · exact hx _ _ hp
    exact ha j
  · exact prod_pos fun j _ => by simpa [tremble] using blend_pos (x j) (a j) n

variable {J : Menu A}
theorem Layer.region (L : Layer G D.m (ceiling α η) C J)
    (land : Landscape D η b V) (act : ∀ t ∈ C, ¬ G.Statewise t)
    (box : ∀ t ∈ C, α ∈ D.box η t)
    (graph : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Arc G J) s t) :
    Region D η b V C α := by
  refine ⟨land,act,box,?_⟩
  intro s hs t ht
  suffices hh : ∀ v, Relation.ReflTransGen (Arc G J) s v →
      v ∈ C ∧ Relation.ReflTransGen (G.Edge D.m α (3*η) C) s v from (hh t (graph s hs t ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,.refl⟩
  | tail _ h ih =>
    obtain ⟨M,hM,a,ha,ht⟩ := h
    have R := L.contact _ ih.1 M hM
    exact ⟨R.stay a ha _ ht,ih.2.tail (R.edge land.small.1 ih.1 ha ht)⟩

#print axioms Layer.region
end UE.Game.Guardian
