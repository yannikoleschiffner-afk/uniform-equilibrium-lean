import UniformEquilibrium.IndexScore
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Positivity

/-! Explicit Euclidean projection to each probability simplex.
The common threshold is a maximum over the nonempty action subsets.
No tie-breaking enters the projection or its continuity proof. -/
noncomputable section
namespace UE.Index
open Finset Topology Discounted
open scoped Classical
variable {T : Type} [Fintype T] [Nonempty T]

private def faces (T : Type) [Fintype T] : Finset (Finset T) :=
  univ.filter (fun t => t.Nonempty)

omit [Nonempty T] in
private theorem faces_mem {t : Finset T} : t ∈ faces T ↔ t.Nonempty := by
  simp [faces]

private theorem faces_ne : (faces T).Nonempty :=
  ⟨univ, faces_mem.mpr univ_nonempty⟩

private def level (v : T → ℝ) (t : Finset T) :=
  ((∑ a ∈ t, v a) - 1) / (t.card : ℝ)

def threshold (v : T → ℝ) := (faces T).sup' faces_ne (level v)

theorem continuous_threshold : Continuous (threshold (T := T)) := by
  refine Continuous.finset_sup'_apply (f := fun t v => level v t) faces_ne ?_
  intro t _
  exact ((continuous_finsetSum _ (fun a _ => continuous_apply a)).sub continuous_const).div_const _

private theorem threshold_sum (v : T → ℝ) :
    ∑ d, max 0 (v d - threshold v) = 1 := by
  apply le_antisymm
  · let t := univ.filter fun d => threshold v < v d
    have eq : ∑ d ∈ t, max 0 (v d - threshold v) = ∑ d, max 0 (v d - threshold v) :=
      sum_filter_of_ne fun d _ hn => lt_of_not_ge (fun h => hn (max_eq_left (sub_nonpos.mpr h)))
    rw [← eq]
    by_cases ht : t.Nonempty
    · have h : level v t ≤ threshold v := le_sup' (level v) (faces_mem.mpr ht)
      have hp : (0 : ℝ) < t.card := by exact_mod_cast card_pos.mpr ht
      rw [level, div_le_iff₀ hp] at h
      rw [sum_congr rfl (g := fun d => v d - threshold v)
        (fun d hd => max_eq_right (sub_nonneg.mpr (mem_filter.mp hd).2.le)),
        sum_sub_distrib, sum_const, nsmul_eq_mul]
      linarith
    · simp [not_nonempty_iff_eq_empty.mp ht]
  · obtain ⟨t, ht, eq⟩ := exists_mem_eq_sup' faces_ne (level v)
    have hp : (0 : ℝ) < t.card := by exact_mod_cast card_pos.mpr (faces_mem.mp ht)
    have h : threshold v * t.card = ∑ d ∈ t, v d - 1 := (eq_div_iff hp.ne').mp eq
    calc
      _ = ∑ d ∈ t, (v d - threshold v) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        linarith
      _ ≤ ∑ d ∈ t, max 0 (v d - threshold v) := sum_le_sum fun d _ => le_max_right _ _
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => le_max_left _ _

def project (v : T → ℝ) : Law T where
  mass a := max 0 (v a - threshold v)
  pos _ := le_max_left _ _
  total := threshold_sum v

theorem continuous_project : Continuous (project (T := T)) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun d => continuous_const.max ((continuous_apply d).sub continuous_threshold)

omit [Nonempty T] in
theorem law_eq_of_le {p q : Law T} (h : ∀ d, p.mass d ≤ q.mass d) : p = q := by
  apply mass_injective
  funext d
  by_contra hn
  have hh := sum_lt_sum (s := univ) (fun d _ => h d)
    ⟨d, mem_univ _, lt_of_le_of_ne (h d) hn⟩
  rw [p.total, q.total] at hh
  exact lt_irrefl _ hh

theorem project_best (p : Law T) (g : T → ℝ) :
    project (p.mass + g) = p ↔ Best p g := by
  constructor
  · intro eq d hp b
    have hx (a) : max 0 (p.mass a + g a - threshold (p.mass + g)) = p.mass a :=
      congrArg (fun q : Law T => q.mass a) eq
    have hb := (le_max_right _ _).trans_eq (hx b)
    have hd := hx d
    rw [max_def] at hd
    split at hd <;> linarith
  · intro h
    symm
    refine law_eq_of_le fun d => ?_
    rcases (p.pos d).eq_or_lt with he | hp
    · exact he.symm.trans_le ((project _).pos d)
    have le : threshold (p.mass + g) ≤ g d := by
      refine sup'_le _ _ fun t ht => ?_
      have hc : (0 : ℝ) < t.card := by exact_mod_cast card_pos.mpr (faces_mem.mp ht)
      have hh := sum_le_sum (s := t) (fun a _ => h d hp a)
      rw [sum_const, nsmul_eq_mul] at hh
      have hm := (sum_le_univ_sum_of_nonneg (s := t) p.pos).trans_eq p.total
      rw [level, div_le_iff₀ hc]
      simp only [Pi.add_apply, sum_add_distrib]
      linarith
    exact (show p.mass d ≤ p.mass d + g d - threshold (p.mass + g) by linarith).trans
      (le_max_right _ _)

theorem project_mass (p : Law T) : project p.mass = p := by
  simpa only [add_zero] using (project_best p 0).mpr (fun _ _ _ => le_rfl)

variable {I S : Type} {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable [∀ s i, Nonempty (A s i)] {s : S}

def nash (g : Score A s) (x : Mix A s) : Mix A s :=
  fun i => project ((x i).mass + g x i)

theorem nash_iff (g : Score A s) (x : Mix A s) : nash g x = x ↔ x ∈ eqSet g := by
  rw [funext_iff]
  exact forall_congr' fun i => project_best (x i) (g x i)

theorem continuous_nash {P : Type} [TopologicalSpace P] {x : P → Mix A s}
    {g : P → Score A s} (hx : Continuous x) (hg : Continuous (fun p => g p (x p))) :
    Continuous (fun p => nash (g p) (x p)) := by
  refine continuous_pi fun i => continuous_project.comp ?_
  exact ((show Continuous (Law.mass (T := A s i)) from continuous_induced_dom).comp
    ((continuous_apply i).comp hx)).add ((continuous_apply i).comp hg)

theorem isClosed_eqSet {g : Score A s} (hg : Continuous g) : IsClosed (eqSet g) := by
  have eq : eqSet g = {x | nash g x = x} := Set.ext fun x => (nash_iff g x).symm
  rw [eq]
  exact isClosed_eq (continuous_nash (g := fun _ => g) continuous_id hg) continuous_id

#print axioms nash_iff
#print axioms continuous_nash
end UE.Index
