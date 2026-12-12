import UniformEquilibrium.TopGuardianCertificate
import UniformEquilibrium.UniformWitness

/-! Compactness and coordinatewise minimization give one strict exterior
witness per outside action. The witnesses survive small changes in the
coordinate minima, with the original set of products kept fixed. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α β : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}

theorem allowed_compact : IsCompact {x | Allowed G m c s M x} := by
  apply IsClosed.isCompact
  unfold Allowed
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (rectangle_closed M).inter (isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_iInter fun d => ?_)
  exact isClosed_le continuous_const (continuous_play_mean _ _ _)

theorem excess_cont (G : Game A) (C : Finset S) (u : S → I → ℝ) (i : I) (d : A s i) :
    Continuous (fun p : (I → ℝ) × Mix A s => excess G C p.1 u p.2 i d) := by
  unfold excess Law.mean
  refine continuous_finsetSum _ fun t _ => Continuous.mul ?_ ?_
  · exact (continuous_play_mean i (fun a : Joint A s => (G.move s a).mass t) d).comp continuous_snd
  change Continuous (fun p : (I → ℝ) × Mix A s => if t ∈ C then (0 : ℝ) else u t i - p.1 i)
  by_cases ht : t ∈ C
  · simp only [ht,↓reduceIte]
    exact continuous_const
  simp only [ht,↓reduceIte]
  exact continuous_const.sub ((continuous_apply i).comp continuous_fst)

theorem uniform {K : Set (Mix A s)} (hc : IsCompact K) (hn : K.Nonempty)
    {i : I} (d : A s i)
    (test : ∀ x ∈ K, ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0) :
    ∃ u, Exterior D η U C u ∧ ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, excess G C α u x i d ≤ -b := by
  let P (x : Mix A s) (t : S) :=
    if t ∈ C then 0 else (transition G (Function.update x i (Discounted.pure d))).mass t
  let B (t : S) := {r : ℝ | ∃ v : I → ℝ, v i = r ∧
    (t ∉ C → (G.Statewise t → v = D.v t) ∧
      (¬ G.Statewise t → v ∈ U t ∧ v ∈ interior (D.box η t)))}
  have eq (x : Mix A s) (u : S → I → ℝ) :
      excess G C α u x i d = ∑ t, P x t * (u t i - α i) := by
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ C <;> simp [P,ht]
  have cont (t : S) : ContinuousOn (fun x => P x t) K := by
    by_cases ht : t ∈ C
    · simp [P,ht,continuousOn_const]
    simp only [P,ht,↓reduceIte]
    exact (continuous_play_mean i (fun a : Joint A s => (G.move s a).mass t) d).continuousOn
  have pos (x) (_ : x ∈ K) (t) : 0 ≤ P x t := by
    unfold P
    split
    · exact le_rfl
    exact Law.pos _ _
  have case' (x) (hx : x ∈ K) : ∃ v : S → ℝ, (∀ t, v t ∈ B t) ∧
      ∑ t, P x t * (v t - α i) < 0 := by
    obtain ⟨u,hu,low⟩ := test x hx
    rw [eq] at low
    exact ⟨fun t => u t i,fun t => ⟨u t,rfl,hu t⟩,low⟩
  obtain ⟨v,hv,b,hb,h⟩ := Witness.uniform hc hn pos cont case'
  choose u hu hu' using hv
  refine ⟨u,hu',b,hb,?_⟩
  intro x hx
  simpa only [eq,hu] using h x hx

abbrev Choice (A : S → I → Type) :=
  ∀ s, (∀ i, Finset (A s i)) → ∀ i, A s i → S → I → ℝ

def Fixed (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) (F : Choice A) (β : I → ℝ) :=
  ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i → Exterior D η U C (F s M i d) ∧
    ∀ x, Allowed G D.m (ceiling α η) s M x → excess G C β (F s M i d) x i d < 0

theorem Certificate.fixed (P : Certificate D η U α C J) :
    ∃ F, Fixed D η U α C J F α := by
  have h (s) (M) (i) (d : A s i) : ∃ u, s ∈ C → M ∈ J s → d ∉ M i →
      Exterior D η U C u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
        excess G C α u x i d < 0 := by
    by_cases ok : s ∈ C ∧ M ∈ J s ∧ d ∉ M i
    · obtain ⟨hs,hM,hd⟩ := ok
      obtain ⟨u,hu,b,hb,h⟩ := uniform (K := {x | Allowed G D.m (ceiling α η) s M x})
        allowed_compact (P.prepared s hs M hM) d (fun x hx => P.tests s hs M hM x hx i d hd)
      exact ⟨u,fun _ _ _ => ⟨hu,fun x hx => (h x hx).trans_lt (neg_lt_zero.mpr hb)⟩⟩
    exact ⟨0,fun h k l => (ok ⟨h,k,l⟩).elim⟩
  choose F hF using h
  exact ⟨F,fun s hs M hM i d hd => hF s M i d hs hM hd⟩

theorem Fixed.near {F : Choice A} (h : Fixed D η U α C J F β) :
    ∀ᶠ γ in 𝓝 β, Fixed D η U α C J F γ := by
  unfold Fixed
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun M => eventually_all.mpr fun hM =>
    eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
  obtain ⟨hu,hh⟩ := h s hs M hM i d hd
  let P (γ : I → ℝ) (x : Mix A s) := excess G C γ (F s M i d) x i d < 0
  have ev : ∀ᶠ γ in 𝓝 β, ∀ x ∈ {x | Allowed G D.m (ceiling α η) s M x}, P γ x := by
    refine allowed_compact.eventually_forall_of_forall_eventually (P := P) ?_
    intro x hx
    have hcont := (excess_cont G C (F s M i d) i d).tendsto (β,x)
    exact hcont.eventually (gt_mem_nhds (hh x hx))
  exact ev.mono fun _ hz => ⟨hu,hz⟩

#print axioms Certificate.fixed
#print axioms Fixed.near
end UE.Game.Guardian
