import UniformEquilibrium.NestedBasic

/-!
A rare unilateral departure can be tested by mixing its distinguished
action into the original product. At a limit of zero conditional hazard
the only minimal groups passing this test have at least two members.
-/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

open UE.RareGroups
local instance {T : Type} [Fintype T] : MetricSpace (Law T) :=
  MetricSpace.induced Law.mass mass_injective inferInstance

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem inactive (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (a : Joint A s) (h : Esc G C s a = 0) : (G.move s a).mean f = 0 := by
  refine (Law.congr_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0)
  intro t ht
  exact hf t (by_contra fun hn => h.not_gt ((esc_pos _ _).mpr ⟨t,ht,hn⟩))

def detector (G : Game A) (C : Finset S) (s : S) (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0) :
    Isolation.Model (A s) (Mix A s) where
  x := raw
  g := Esc G C s
  F _ a := (G.move s a).mean f
  gap x v := chance G C x v.1 v.2
  box := raw_box
  pos := esc_nonneg _
  inactive _ := inactive f hf
  cx i d := (continuous_mass d).comp (continuous_apply i)
  cf _ := continuous_const
  cg _ := chance_cont _ _

def JointLoss (G : Game A) (C : Finset S) (s : S) (f : S → ℝ) (x : Mix A s) :=
  ∀ a J q π, G.MinimalExit C x a J q π → (∀ i, J ≠ {i}) → π.mean f < 0

theorem detect (hx : G.Stays C x) (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (h : JointLoss G C s f x) : (detector G C s f hf).Tested x := by
  intro L hL hm hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  obtain ⟨r,π,ex⟩ := minimal_coalition (hazard_zero hx) (mem_filter.mp hz).2 hm
  have large (i : I) (he : team x z = {i}) : False := by
    have hi : i ∈ team x z := he.symm ▸ mem_singleton_self i
    have low : chance G C x i (z i) ≤ 0 :=
      hg ⟨i,z i⟩ ((mem_changed _ _ i _).mpr ⟨hi,rfl⟩)
    rw [chance_forced, ← he, hazard_eq ex.exit] at low
    exact ex.positive.not_ge low
  change coeff (raw x) (Esc G C s) (raw x) (fun a => (G.move s a).mean f)
    (changes (raw x) z) < 0
  rw [minimal_coeff hm _ (inactive f hf), ← transition_mean, expect_zero ex.exit hf]
  exact mul_neg_of_pos_of_neg ex.positive (h _ _ _ _ ex large)

theorem low_probe (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (h : (detector G C s f hf).Local x b) (hb : 0 < b)
    (hx : G.Stays C x) (stay : ∀ K, K ⊂ J → G.Stays C (force x a K))
    (small : ∀ i ∈ J, chance G C x i (a i) < b) :
    (transition G (force x a J)).mean f ≤ -b * hazard G C (force x a J) := by
  have tl := tremble_limit x a J
  have near : ∀ᶠ n in atTop, (detector G C s f hf).Near (tremble x a J n) b := by
    refine eventually_all.mpr ?_
    rintro ⟨i,d⟩
    by_cases ha : 0 < (x i).mass d ∨ (i ∈ J ∧ d = a i)
    · have hlt : chance G C x i d < b := by
        rcases ha with hp | ⟨hi,rfl⟩
        · rwa [chance_zero hx _ _ hp]
        exact small i hi
      have lim := ((chance_cont (G := G) (C := C) i d).tendsto x).comp tl
      exact (lim.eventually (ge_mem_nhds hlt)).mono fun _ hn _ => hn
    exact Eventually.of_forall fun n hn =>
      (ha (tremble_support x a J n i d
        (((tremble x a J n i).pos d).lt_of_ne (Ne.symm hn)))).elim
  obtain ⟨n,ln,nn⟩ := ((tl.eventually h).and near).exists
  have le : (transition G (tremble x a J n)).mean f ≤
      -b * hazard G C (tremble x a J n) := by
    rw [transition_mean, hazard_prob]
    exact ln nn
  rw [force_scale stay n f hf, hazard_scale stay n, mul_left_comm (-b)] at le
  exact le_of_mul_le_mul_left le (by positivity)

theorem uniform_probe (m : S → I → ℝ) (w : I → ℝ) (η : ℝ)
    (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (test : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x → JointLoss G C s f x) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
      (∀ i ∈ J, chance G C x i (a i) < b) →
      (transition G (force x a J)).mean f ≤ -b * hazard G C (force x a J) := by
  have per (s : S) : ∃ b : ℝ, 0 < b ∧
      (s ∈ C → ∀ x : Mix A s, G.Admits m w η C x → (detector G C s f hf).Local x b) := by
    by_cases hs : s ∈ C
    · obtain ⟨b,hb,h⟩ := (detector G C s f hf).neighborhood (compact_admits m s)
        (fun x hx => detect hx.1 f hf (test _ hs x hx))
      exact ⟨b,hb,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (hs h).elim⟩
  choose d pd locald using per
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ ∀ s, b ≤ d s :=
    (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and (eventually_all.mpr fun s =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pd s)))
  obtain ⟨b,hb,lb⟩ := h.exists
  exact ⟨b,hb,fun s hs x hx a J =>
    low_probe f hf ((detector G C s f hf).shrink (lb s) (locald s hs x hx)) hb hx.1⟩

#print axioms uniform_probe
end UE.Game.Nested
