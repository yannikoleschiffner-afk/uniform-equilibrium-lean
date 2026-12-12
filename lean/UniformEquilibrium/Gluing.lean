import UniformEquilibrium.BasicImports
import UniformEquilibrium.UniformWitness
import UniformEquilibrium.RestrictedRows

/-! Part J §6.3, the change of witnessing set on a single side of a
merger. U is the projection onto the deviating player's coordinate of
the available interior labels in a fixed completion. V gives the choices
above the merger. The two sets of states need not be nested. -/
noncomputable section
namespace UE.Witness
open Finset Switching
variable {S Z : Type} [DecidableEq S] [Fintype S] [TopologicalSpace Z]
variable {C B : Finset S} {r : S → S → Prop} {s : S}
variable {U V : S → Set ℝ} {α : ℝ} {K : Set Z} {P : Z → S → ℝ}

omit [DecidableEq S] [Fintype S] in
theorem common_on_sink (bot : Bottom r C) (sc : s ∈ C)
    (edge : ∀ x ∈ C, ∀ y, r x y → U x = U y) : ∀ t ∈ C, U t = U s := by
  have aux (t : S) (path : Relation.ReflTransGen r s t) : t ∈ C ∧ U t = U s := by
    induction path with
    | refl => exact ⟨sc, rfl⟩
    | tail _ h ih => exact ⟨bot.2.1 _ ih.1 _ h, (edge _ ih.1 _ h).symm.trans ih.2⟩
  exact fun t ht => (aux t (bot.2.2 s sc t ht)).2

omit [DecidableEq S] [Fintype S] in
/-- An omitted controller action with a strictly inferior target cannot
point into the new sink, and its original witness remains usable. -/
theorem omitted_target (bot : Bottom r C) (sc : s ∈ C)
    (edge : ∀ x ∈ C, ∀ y, r x y → U x = U y) (floor : IsGLB (U s) α)
    (up : ∀ t, U t ⊆ V t) {t : S} {u : ℝ} (mem : u ∈ U t) (loss : u < α) :
    t ∉ C ∧ u ∈ V t := by
  refine ⟨fun ht => ?_, up t mem⟩
  rw [common_on_sink bot sc edge t ht] at mem
  exact not_lt_of_ge (floor.1 mem) loss

def outside (B : Finset S) (P : Z → S → ℝ) (z : Z) (t : S) : ℝ :=
  if t ∈ B then 0 else P z t

/-- Replace a family of product-specific strict exterior witnesses on B by
a common witness on the new sink C, with a uniform strict margin. Only
the new sink has to communicate. No reachability on B is assumed. -/
theorem transfer (bot : Bottom r C) (sc : s ∈ C)
    (edge : ∀ x ∈ C, ∀ y, r x y → U x = U y) (floor : IsGLB (U s) α)
    (old : ∀ t ∈ B, U t = U s) (up : ∀ t, U t ⊆ V t)
    (compact : IsCompact K) (ne : K.Nonempty)
    (pos : ∀ z ∈ K, ∀ t, 0 ≤ P z t) (mass : ∀ z ∈ K, ∑ t, P z t ≤ 1)
    (cont : ∀ t, ContinuousOn (fun z => P z t) K)
    (tests : ∀ z ∈ K, ∃ u : S → ℝ, (∀ t, t ∉ B → u t ∈ U t) ∧
      (∑ t, outside B P z t * (u t - α)) < 0) :
    ∃ w : S → ℝ, (∀ t, w t ∈ V t) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ K, (∑ t, outside C P z t * (w t - α)) ≤ -c := by
  have offpos (z) (hz : z ∈ K) (t) : 0 ≤ outside B P z t := by
    unfold outside
    split
    · exact le_rfl
    · exact pos z hz t
  have offcont (t) : ContinuousOn (fun z => outside B P z t) K := by
    by_cases tb : t ∈ B
    · simp only [outside, ite_eq_left tb]
      exact continuousOn_const
    · simp only [outside, ite_eq_right tb]
      exact cont t
  have filled (z) (hz : z ∈ K) : ∃ v : S → ℝ, (∀ t, v t ∈ U t) ∧
      (∑ t, outside B P z t * (v t - α)) < 0 := by
    obtain ⟨u, mem, neg⟩ := tests z hz
    obtain ⟨a, ha, _⟩ := floor.exists_between (lt_add_one α)
    refine ⟨fun t => if t ∈ B then a else u t, ?_, ?_⟩
    · intro t
      change (if t ∈ B then a else u t) ∈ U t
      split
      · next tb => rw [old t tb]; exact ha
      · next tb => exact mem t tb
    · refine lt_of_eq_of_lt (sum_congr rfl fun t _ => ?_) neg
      by_cases tb : t ∈ B <;> simp [outside, tb]
  obtain ⟨v, mem, b, pb, neg⟩ := uniform compact ne offpos offcont filled
  obtain ⟨a, ha, _, near⟩ := floor.exists_between (show α < α + b / 2 by linarith)
  let w (t : S) := if t ∈ B then a else v t
  refine ⟨w, ?_, b / 2, half_pos pb, fun z hz => ?_⟩
  · intro t
    apply up t
    unfold w
    split
    · next tb => rw [old t tb]; exact ha
    · exact mem t
  have each (t : S) : outside C P z t * (w t - α) ≤
      outside B P z t * (v t - α) + P z t * (b / 2) := by
    have pt := pos z hz t
    have cost := mul_nonneg pt (half_pos pb).le
    by_cases tb : t ∈ B
    · by_cases tc : t ∈ C
      · simpa [outside, tc, tb] using cost
      · simpa [outside, tc, tb, w] using
          mul_le_mul_of_nonneg_left (show a - α ≤ b / 2 by linarith) pt
    · by_cases tc : t ∈ C
      · have ht := mem t
        rw [common_on_sink bot sc edge t tc] at ht
        have nonneg := mul_nonneg pt (sub_nonneg.mpr (floor.1 ht))
        simpa [outside, tc, tb] using add_nonneg nonneg cost
      · simpa [outside, tc, tb, w] using le_add_of_nonneg_right
          (a := P z t * (v t - α)) cost
  have bound := sum_le_sum (s := univ) (fun t _ => each t)
  rw [sum_add_distrib, ← sum_mul] at bound
  exact bound.trans ((add_le_add (neg z hz)
    (mul_le_of_le_one_left (half_pos pb).le (mass z hz))).trans (by linarith))

#print axioms transfer
#print axioms omitted_target
end UE.Witness
