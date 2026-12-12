import UniformEquilibrium.NestedBounds

/-! Local isolation is a statement at a positive cutoff. It also
applies along paths when the selected class first shrinks, by using
the older weighted sum at the point of contraction. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Device
open UE.RareGroups
local instance {T : Type} [Fintype T] : MetricSpace (Law T) :=
  MetricSpace.induced Law.mass mass_injective inferInstance
variable [∀ s i, Nonempty (A s i)]
variable {P : Type} [MetricSpace P] {T : P → Device I S}
variable {F : P → Mix A s → Joint A s → ℝ}
    (ct : Varies T)
    (cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a))
    (off : ∀ p x a, Esc G C s a = 0 → F p x a = 0)

def model (ct : Varies T)
    (cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a))
    (off : ∀ p x a, Esc G C s a = 0 → F p x a = 0) :
    Isolation.Model (A s) (P × Mix A s) where
  x v := raw v.2
  g := Esc G C s
  F v := F v.1 v.2
  gap v d := univ.sup' univ_nonempty ((T v.1).score G s v.2 d.1) - (T v.1).score G s v.2 d.1 d.2
  box v := raw_box _
  pos := esc_nonneg _
  inactive v := off v.1 v.2
  cx i d := (continuous_mass d).comp ((continuous_apply i).comp continuous_snd)
  cf := cf
  cg d := by
    have hc := (continuous_apply d.1).comp ((ct.comp continuous_fst).score G
      (X := fun v : P × Mix A s => v.2) continuous_snd)
    exact (Continuous.finset_sup'_apply
      (f := fun a (v : P × Mix A s) => (T v.1).score G s v.2 d.1 a) univ_nonempty
      (fun a _ => (continuous_apply a).comp hc)).sub ((continuous_apply d.2).comp hc)

variable {p : P}

theorem checked (hx : x ∈ (T p).Z G C s) (test : (T p).Tested G C s)
    (eq : F p = (T p).F G s) : (model ct cf off).Tested (p,x) := by
  intro L hL hm hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  obtain ⟨r,π,ex⟩ := minimal_coalition hx.2 (mem_filter.mp hz).2 hm
  change coeff (raw x) (Esc G C s) (raw x) (F p x) (changes (raw x) z) < 0
  rw [minimal_coeff hm _ (off p x),eq]
  refine test x hx z _ _ _ ex (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi d
  have he := hg ⟨i,z i⟩ ((mem_changed _ _ i _).mpr ⟨hi,rfl⟩)
  exact (le_sup' ((T p).score G s x i) (mem_univ d)).trans (sub_nonpos.mp he)

theorem near {v : P × Mix A s} {e : ℝ} (h : Near ((T v.1).score G s) v.2 e) :
    (model ct cf off).Near v e := by
  intro d hd
  have hp := ((v.2 d.1).pos d.2).lt_of_ne (Ne.symm hd)
  exact sub_le_iff_le_add'.mpr (sup'_le _ _ (fun a _ => h d.1 d.2 hp a))

include ct cf off in
theorem isolate (hx : x ∈ (T p).Z G C s) (test : (T p).Tested G C s)
    (eq : F p = (T p).F G s) :
    ∀ᶠ v : P × Mix A s in 𝓝 (p,x), v.2 ∈ eqSet ((T v.1).score G s) →
      0 ≤ (joint v.2).mean (F v.1 v.2) → hazard G C v.2 = 0 := by
  have hn := (model ct cf off).isolation (isCompact_singleton (x := (p,x)))
    (by rintro _ rfl; exact checked ct cf off hx test eq) _ rfl
  filter_upwards [hn] with v hv best pos
  rw [hazard_prob]
  refine hv (near ct cf off ?_) pos
  exact fun i d hd a => by rw [add_zero]; exact best i d hd a

variable {R : Device I S} {m : S → I → ℝ}

theorem closed (R : Device I S) (G : Game A) (C : Finset S) (s : S) :
    IsClosed (R.Z G C s) := by
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  exact (isClosed_eqSet (R.continuous_score G s)).inter (isClosed_eq hc continuous_const)

theorem Sound.loss (h : R.Sound m η α C) (ht : R.Tested G C s) : R.Loss G C s := by
  let T : ℝ → Device I S := fun _ => R
  let F : ℝ → Mix A s → Joint A s → ℝ := fun _ => R.F G s
  have ct : Varies T := varies_const _
  have cf : ∀ a, Continuous (fun v : ℝ × Mix A s => F v.1 v.2 a) :=
    fun a => (ct.comp continuous_fst).corner G continuous_snd a
  have off : ∀ p x a, Esc G C s a = 0 → F p x a = 0 := fun _ => h.off G
  let f (x : Mix A s) : ℝ × Mix A s := (0,x)
  have hc : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨b,hb,hb'⟩ := (model ct cf off).neighborhood
    ((R.closed G C s).isCompact.image hc) (by
      rintro _ ⟨x,hx,rfl⟩
      exact checked ct cf off hx ht rfl)
  refine ⟨b,b,hb,hb,?_⟩
  intro x hx
  filter_upwards [(hc.tendsto x).eventually (hb' _ ⟨x,hx,rfl⟩)] with y hy hn
  rw [← R.identity G s,hazard_prob]
  exact hy (near ct cf off hn)

theorem Sound.positive (h : R.Sound D.m η α C) (hs : s ∈ C)
    (hx : x ∈ eqSet (R.score G s)) : 0 ≤ (joint x).mean (R.F G s x) := by
  rw [identity]
  refine sum_nonneg fun i _ => ?_
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul]
  obtain ⟨d,hd⟩ := (row_of_tendsto G i ((D.floors.converges D.caps) i) s).2 (R.tilt G x i)
  rw [h.tight i hw s hs] at hd
  exact mul_nonneg (h.nonneg i) ((sub_nonneg.mpr hd).trans
    ((h.dominates G x i d).trans ((eqSet_iff _ _).mp hx i d)))

#print axioms Sound.loss
end Device
end UE.Game.Nested
