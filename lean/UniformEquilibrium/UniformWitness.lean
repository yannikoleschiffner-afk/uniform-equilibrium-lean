import UniformEquilibrium.BasicImports

/-! Guardian §§2, 6–7. For one outside change, the feasible owner coordinates
at different exterior states may be chosen independently. The exit weights
need not sum to one. -/
noncomputable section
namespace UE.Witness
open Finset Filter Topology

variable {T Z : Type} [Fintype T] {U : T → Set ℝ} {α : ℝ}

/-- Every distribution may initially have a different witness. Compact
induction combines the local witnesses by taking the smaller feasible
coordinate at each state and the smaller of the two margins. -/
theorem uniform [TopologicalSpace Z] {K : Set Z} {P : Z → T → ℝ}
    (hc : IsCompact K) (hne : K.Nonempty) (hp : ∀ z ∈ K, ∀ t, 0 ≤ P z t)
    (hcont : ∀ t, ContinuousOn (fun z => P z t) K)
    (tests : ∀ z ∈ K, ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧ (∑ t, P z t * (u t - α)) < 0) :
    ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, (∑ t, P z t * (u t - α)) ≤ -b := by
  let F (u : T → ℝ) (z : Z) := ∑ t, P z t * (u t - α)
  have mono {u v : T → ℝ} {z : Z} (hz : z ∈ K) (le : ∀ t, u t ≤ v t) :
      F u z ≤ F v z :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (le t) α) (hp z hz t)
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨u₀, hu₀, _⟩ := tests z₀ hz₀
  let good (s : Set Z) := ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ s, z ∈ K → F u z ≤ -b
  have all : good K := by
    refine hc.induction_on (p := good) ⟨u₀, hu₀, 1, zero_lt_one, by simp⟩ ?_ ?_ ?_
    · rintro s t sub ⟨u, hu, b, hb, h⟩
      exact ⟨u, hu, b, hb, fun z hz => h z (sub hz)⟩
    · rintro s t ⟨u, hu, b, hb, hs⟩ ⟨v, hv, c, hc', ht⟩
      refine ⟨fun i => min (u i) (v i), ?_, min b c, lt_min hb hc', ?_⟩
      · intro i
        change min (u i) (v i) ∈ U i
        rcases min_choice (u i) (v i) with h | h
        · exact h.symm ▸ hu i
        · exact h.symm ▸ hv i
      · rintro z (h | h) hz
        · exact (mono hz fun _ => min_le_left _ _).trans
            ((hs z h hz).trans (neg_le_neg (min_le_left _ _)))
        · exact (mono hz fun _ => min_le_right _ _).trans
            ((ht z h hz).trans (neg_le_neg (min_le_right _ _)))
    · intro z hz
      obtain ⟨u, hu, h⟩ := tests z hz
      obtain ⟨r, hr, hr'⟩ := exists_between h
      have cont : ContinuousOn (F u) K :=
        continuousOn_finsetSum _ fun t _ => (hcont t).mul continuousOn_const
      refine ⟨{y | F u y < r}, (cont z hz).eventually (gt_mem_nhds hr),
        u, hu, -r, neg_pos.mpr hr', ?_⟩
      intro y hy _
      rw [neg_neg]
      exact le_of_lt hy
  obtain ⟨u, hu, b, hb, h⟩ := all
  exact ⟨u, hu, b, hb, fun z hz => h z hz hz⟩

/-- Testing all pure corners gives a single witness for every mixture,
including mixtures supported on a restricted set of retained corners. -/
theorem mixtures [Fintype Z] [Nonempty Z] {P : Z → T → ℝ}
    (hp : ∀ z t, 0 ≤ P z t)
    (tests : ∀ z, ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧ (∑ t, P z t * (u t - α)) < 0) :
    ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧ ∃ b : ℝ, 0 < b ∧
      ∀ p : Z → ℝ, (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
        (∑ t, (∑ z, p z * P z t) * (u t - α)) ≤ -b := by
  let : TopologicalSpace Z := ⊥
  obtain ⟨u, hu, b, hb, h⟩ :=
    uniform (P := P) (U := U) (α := α) (Set.finite_univ.isCompact) Set.univ_nonempty
      (fun z _ => hp z) (fun _ => continuous_bot.continuousOn) (fun z _ => tests z)
  refine ⟨u, hu, b, hb, ?_⟩
  intro p hpos hsum
  calc
    _ = ∑ z, p z * (∑ t, P z t * (u t - α)) := by
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ ≤ ∑ z, p z * (-b) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z (Set.mem_univ _)) (hpos z)
    _ = -b := by rw [← sum_mul, hsum, one_mul]

/-- When a restriction creates additional exterior states, choose labels
near the old coordinate infimum. Their total contribution costs at most
half the margin, uniformly over all tests. Here `F` is the old sum after
any nonnegative terms have been dropped. -/
theorem extend {K : Set Z} {F : Z → ℝ} {P : Z → T → ℝ} {b : ℝ}
    (hb : 0 < b) (old : ∀ z ∈ K, F z ≤ -b)
    (hp : ∀ z ∈ K, ∀ t, 0 ≤ P z t) (mass : ∀ z ∈ K, (∑ t, P z t) ≤ 1)
    (near : ∀ t, ∀ ε : ℝ, 0 < ε → ∃ x ∈ U t, x ≤ α + ε) :
    ∃ u : T → ℝ, (∀ t, u t ∈ U t) ∧
      ∀ z ∈ K, F z + (∑ t, P z t * (u t - α)) ≤ -(b / 2) := by
  have half := half_pos hb
  choose u hu bound using fun t => near t (b / 2) half
  refine ⟨u, hu, ?_⟩
  intro z hz
  have extra : (∑ t, P z t * (u t - α)) ≤ b / 2 := by
    calc
      _ ≤ ∑ t, P z t * (b / 2) :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (sub_le_iff_le_add'.mpr (bound t)) (hp z hz t)
      _ ≤ b / 2 := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left half.le (mass z hz)
  calc
    _ ≤ -b + b / 2 := add_le_add (old z hz) extra
    _ = -(b / 2) := by rw [add_comm, ← sub_eq_add_neg, ← neg_sub, sub_half]

#print axioms uniform
#print axioms mixtures
#print axioms extend
end UE.Witness
