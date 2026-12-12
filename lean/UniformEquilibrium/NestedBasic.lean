import UniformEquilibrium.BlockExit
import UniformEquilibrium.TopCertificate

/-! The estimates below are stated for unconditioned transitions.
This permits comparisons with a larger class even when it is never left. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

def chance (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) : ℝ :=
  (G.response x i d).mean (outside C)

theorem chance_eq (i : I) (d : A s i) :
    chance G C x i d = (play i x d).mean (Esc G C s) :=
  response_mean G x i d (outside C)

theorem chance_cont (i : I) (d : A s i) :
    Continuous (fun x : Mix A s => chance G C x i d) := by
  simp only [chance_eq]
  exact continuous_play_mean _ _ _

theorem chance_zero (hx : G.Stays C x) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    chance G C x i d = 0 := by
  apply hazard_zero
  intro t ht
  by_contra hn
  have he := hx.zero_entry i d hd t
  simp only [kernel, hn, ↓reduceIte] at he
  exact ht.ne' he

theorem compact_admits (m : S → I → ℝ) (s : S) :
    IsCompact {x : Mix A s | G.Admits m w η C x} := by
  apply IsClosed.isCompact
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard, transition_mean]
    exact continuous_joint_mean _
  have eq : {x : Mix A s | G.Admits m w η C x} =
      {x | hazard G C x = 0} ∩ ⋂ i, ⋂ d, {x | G.ordinary s m x i d ≤ w i + η} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred, Admits]
    exact and_congr ⟨hazard_zero, fun h => hazard_closed h.le⟩ Iff.rfl
  rw [eq]
  exact (isClosed_eq hc continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun d => isClosed_le (continuous_play_mean _ _ _) continuous_const)

theorem zero_off {f : S → ℝ} (hf : ∀ t ∈ C, f t = 0) (hx : G.Stays C x) :
    (transition G x).mean f = 0 :=
  (Law.congr_support _ (g := fun _ => 0) (fun t ht => hf t (hx t ht))).trans (Law.const _ 0)

theorem force_scale (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (n : ℕ)
    (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0) :
    (transition G (tremble x a J n)).mean f =
      (1 / (n+1 : ℝ)) ^ J.card * (transition G (force x a J)).mean f := by
  rw [transition_mean, transition_mean]
  refine tremble_factor _ _ _ _ _ fun K hk => ?_
  rw [← transition_mean]
  exact zero_off hf (h K hk)

theorem hazard_scale (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (n : ℕ) :
    hazard G C (tremble x a J n) =
      (1 / (n+1 : ℝ)) ^ J.card * hazard G C (force x a J) :=
  force_scale h n (outside C) (fun _ ht => ite_eq_left ht)

theorem larger (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (hj : J.Nonempty)
    (hp : 0 < hazard G C (force x a J)) :
    ∃ π, G.MinimalExit C x a J (hazard G C (force x a J)) π := by
  obtain ⟨π,hπ⟩ := conditioned _ hp
  exact ⟨π,hj,hp,hπ,h⟩

theorem hazard_eq (h : G.Exit C x q ρ) : hazard G C x = q := by
  have e := h.mean (fun _ => 1)
  rw [Law.const, mul_one] at e
  exact (transition_mean x (outside C)).trans e

theorem expect (h : G.Exit C x q ρ) (f : S → ℝ) :
    (transition G x).mean (fun t => if t ∈ C then 0 else f t) = q * ρ.mean f :=
  (transition_mean _ _).trans (h.mean f)

theorem expect_zero (h : G.Exit C x q ρ) {f : S → ℝ} (hf : ∀ t ∈ C, f t = 0) :
    (transition G x).mean f = q * ρ.mean f := by
  rw [← expect h f]
  exact Law.congr_support _ (fun t _ => by split; exact hf _ ‹_›; rfl)

theorem extend_stay (h : G.MinimalExit C x a J q ρ) (hc : C ⊆ B) :
    ∀ K, K ⊂ J → G.Stays B (force x a K) := fun K hk => (h.stay K hk).mono hc

theorem chance_forced (i : I) :
    chance G C x i (a i) = hazard G C (force x a {i}) := by rw [force_one]; rfl

theorem chance_le (h : G.MinimalExit C x a J q ρ) (hc : C ⊆ B) (i : I)
    (hi : i ∈ J) : chance G B x i (a i) ≤ hazard G B (force x a J) := by
  rw [chance_forced]
  by_cases he : J = {i}
  · rw [he]
  have sub := singleton_subset_iff.mpr hi
  rw [hazard_zero (extend_stay h hc {i} ⟨sub, fun hv => he (Subset.antisymm hv sub)⟩)]
  exact hazard_nonneg _

end UE.Game.Nested
