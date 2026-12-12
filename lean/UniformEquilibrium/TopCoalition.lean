import UniformEquilibrium.TopTests
import UniformEquilibrium.Coalition

/-! Identification of a minimal rare group with an actual coalition
exit. Its signed coefficient is the expectation under the forced
actions, with the original independent marginals elsewhere. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open UE.RareGroups
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {s : S}

theorem conditioned (x : Mix A s) (h : 0 < hazard G C x) :
    ∃ π : Law S, G.Exit C x (hazard G C x) π := by
  let p := transition G x
  let f (t : S) := if t ∈ C then 0 else p.mass t
  have eq (t : S) : f t = p.mass t * outside C t := by
    unfold f outside
    split <;> simp
  let π : Law S := {
    mass := fun t => f t / hazard G C x
    pos := fun t => div_nonneg (by unfold f; split; exact le_rfl; exact p.pos _) h.le
    total := by
      rw [← sum_div,div_eq_iff h.ne',one_mul]
      exact sum_congr rfl fun t _ => eq t
  }
  exact ⟨π, fun t => (mul_div_cancel₀ (f t) h.ne').symm⟩

section
omit [Fintype S]

def team (x : Mix A s) (a : Joint A s) : Finset I :=
  univ.filter (fun i => (x i).mass (a i) = 0)

theorem mem_changed (x : Mix A s) (a : Joint A s) (i : I) (d : A s i) :
    (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) a ↔ i ∈ team x a ∧ a i = d := by
  simp [changes,team,raw]
  intro _
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem changed_iff (x : Mix A s) (a z : Joint A s) :
    changes (raw x) z = changes (raw x) a ↔
      team x z = team x a ∧ ∀ i ∈ team x a, z i = a i := by
  constructor
  · intro h
    have e (i : I) (d : A s i) := (mem_changed x z i d).symm.trans
      ((h ▸ Iff.rfl : (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) z ↔
        (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) a).trans (mem_changed x a i d))
    constructor
    · ext i
      exact ⟨fun hi => ((e _ _).mp ⟨hi,rfl⟩).1,fun hi => ((e _ _).mpr ⟨hi,rfl⟩).1⟩
    exact fun i hi => ((e _ _).mpr ⟨hi,rfl⟩).2
  rintro ⟨eq,h⟩
  ext ⟨i,d⟩
  rw [mem_changed,mem_changed,eq]
  by_cases hi : i ∈ team x a
  · rw [h i hi]
  simp [hi]

theorem force_eq_core (x : Mix A s) (a z : Joint A s)
    (h : changes (raw x) z = changes (raw x) a) :
    (joint (force x a (team x a))).mass z = core (raw x) (raw x) z := by
  obtain ⟨hz,he⟩ := (changed_iff x a z).mp h
  change (∏ i, (force x a (team x a) i).mass (z i)) = _
  rw [← prod_filter_mul_prod_filter_not univ (fun i => (x i).mass (z i) = 0)]
  have first : (∏ i ∈ team x z, (force x a (team x a) i).mass (z i)) = 1 := by
    rw [hz]
    exact prod_eq_one fun i hi => by simp [force,hi,Discounted.pure,he i hi]
  rw [show (∏ i ∈ univ.filter (fun i => (x i).mass (z i) = 0),
    (force x a (team x a) i).mass (z i)) = 1 from first,one_mul]
  refine prod_congr rfl fun i hi => ?_
  have hn : i ∉ team x a := by
    rw [← hz]
    exact fun h => (mem_filter.mp hi).2 (mem_filter.mp h).2
  simp [force,hn,raw]

theorem team_subset (x : Mix A s) (a z : Joint A s) {K : Finset I}
    (hk : K ⊆ team x a) (hp : 0 < (joint (force x a K)).mass z) :
    team x z ⊆ K ∧ changes (raw x) z ⊆ changes (raw x) a := by
  have sub : team x z ⊆ K := by
    intro i hi
    by_contra hn
    have p := action_of_pos hp i
    simp [force,hn,(mem_filter.mp hi).2] at p
  refine ⟨sub,?_⟩
  rintro ⟨i,d⟩ hi
  obtain ⟨hz,hzi⟩ := (mem_changed x z i d).mp hi
  refine (mem_changed x a i d).mpr ⟨hk (sub hz),?_⟩
  have p := action_of_pos hp i
  have h : z i = a i := by
    by_contra hh
    simp [force,sub hz,Discounted.pure,hh] at p
  exact h.symm.trans hzi

theorem force_positive (x : Mix A s) (a : Joint A s) :
    0 < (joint (force x a (team x a))).mass a := by
  refine prod_pos fun i _ => ?_
  by_cases hi : i ∈ team x a
  · simp [force,hi,Discounted.pure]
  rw [force,ite_eq_right hi]
  exact ((x i).pos _).lt_of_ne (Ne.symm (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)))
end

variable {x : Mix A s} {a : Joint A s}

theorem changed_minimal
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a))
    {K : Finset I} (hk : K ⊆ team x a)
    (z : Joint A s) (hz : 0 < Esc G C s z)
    (hp : 0 < (joint (force x a K)).mass z) :
    changes (raw x) z = changes (raw x) a := by
  have sub := (team_subset x a z hk hp).2
  apply Subset.antisymm sub
  intro u hu
  by_contra hn
  exact hm ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ z,hz⟩),sub,fun h => hn (h hu)⟩

theorem minimal_coalition (hx : hazard G C x = 0)
    (ha : 0 < Esc G C s a)
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a)) :
    ∃ q π, G.MinimalExit C x a (team x a) q π := by
  have pos : 0 < hazard G C (force x a (team x a)) := by
    rw [hazard,transition_mean]
    exact (mul_pos (force_positive x a) ha).trans_le
      (single_le_sum (f := fun z => (joint (force x a (team x a))).mass z * Esc G C s z)
        (fun _ _ => mul_nonneg (Law.pos _ _) (esc_nonneg _ _)) (mem_univ a))
  have ne : (team x a).Nonempty := by
    by_contra hn
    have eq : force x a (team x a) = x := by
      funext i
      simp [force,not_nonempty_iff_eq_empty.mp hn]
    rw [eq,hx] at pos
    exact lt_irrefl _ pos
  obtain ⟨π,hπ⟩ := conditioned _ pos
  refine ⟨_,π,ne,pos,hπ,?_⟩
  intro K hk
  apply hazard_closed
  rw [hazard,transition_mean]
  refine (Law.mono_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0).le
  intro z hz
  by_contra! h
  have eq := (changed_iff x a z).mp (changed_minimal hm hk.1 z h hz)
  exact hk.2 (eq.1 ▸ (team_subset x a z hk.1 hz).1)

theorem minimal_coeff
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a))
    (F : Joint A s → ℝ) (hz : ∀ z, Esc G C s z = 0 → F z = 0) :
    coeff (raw x) (Esc G C s) (raw x) F (changes (raw x) a) =
      (joint (force x a (team x a))).mean F := by
  let p := joint (force x a (team x a))
  unfold coeff
  calc
    _ = ∑ z ∈ (exits (Esc G C s)).filter (fun z => changes (raw x) z = changes (raw x) a),
          p.mass z * F z := by
      exact sum_congr rfl fun z h =>
        congrArg (· * F z) (force_eq_core x a z (mem_filter.mp h).2).symm
    _ = ∑ z ∈ exits (Esc G C s), p.mass z * F z := by
      refine sum_filter_of_ne ?_
      intro z he hn
      have hp := (p.pos z).lt_of_ne (Ne.symm (left_ne_zero_of_mul hn))
      exact changed_minimal hm (Subset.refl _) z (mem_filter.mp he).2 hp
    _ = _ := sum_filter_of_ne fun z _ hn => lt_of_le_of_ne (esc_nonneg _ _)
      (fun he => hn (by rw [hz z he.symm,mul_zero]))


namespace Tests
variable (T : Tests G m c C)

/-- Strict loss is tested only on genuine minimal departures whose
participating actions are best replies at the zero set. -/
def Departures : Prop :=
  ∀ s ∈ C, ∀ x ∈ T.Z s, ∀ (a : Joint A s) (H : Finset I) (q : ℝ) (π : Law S),
    G.MinimalExit C x a H q π → (∀ i ∈ H, (x i).mass (a i) = 0) →
    (∀ i ∈ H, ∀ d, T.g s x i d ≤ T.g s x i (a i)) →
    (joint (force x a H)).mean (T.F s x) < 0

theorem negative (h : T.Departures) : T.Negative := by
  intro s hs x hx J hJ hm hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hJ
  obtain ⟨q,π,hπ⟩ := minimal_coalition hx.2 (mem_filter.mp ha).2 hm
  rw [minimal_coeff hm _ (T.inactive s hs x)]
  exact h s hs x hx a (team x a) q π hπ (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi => hn ⟨i,a i⟩ ((mem_changed x a i _).mpr ⟨hi,rfl⟩))

#print axioms minimal_coalition
#print axioms minimal_coeff
#print axioms negative
end Tests
end UE.Game.Top
