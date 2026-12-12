import UniformEquilibrium.Direction
import UniformEquilibrium.OccupationSafe

/-! Simultaneous pure departures and the corresponding rare product.
On an event inaccessible to every proper subcoalition, the law is the
prescribed pure change multiplied by exactly the product of its mixing
weights. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}

def force (x : Mix A s) (a : Joint A s) (H : Finset I) : Mix A s :=
  fun i => if i ∈ H then Discounted.pure (a i) else x i

def tremble (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ) : Mix A s :=
  fun i => if i ∈ H then blend (x i) (a i) n else x i

section
omit [Fintype S]

omit [Fintype I] in
theorem force_one (x : Mix A s) (a : Joint A s) (i : I) :
    force x a {i} = Function.update x i (Discounted.pure (a i)) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [force]
  simp [force, hj]

omit [Fintype I] in
theorem force_insert (x : Mix A s) (a : Joint A s) (H : Finset I) (i : I) :
    force (force x a {i}) a H = force x a (insert i H) := by
  funext j
  by_cases he : j ∈ H <;> simp [force, he]

omit [Fintype I] in
theorem tremble_limit (x : Mix A s) (a : Joint A s) (H : Finset I) :
    Tendsto (tremble x a H) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i ∈ H
  · simpa only [tremble, hi, ↓reduceIte] using blend_limit (x i) (a i)
  simpa only [tremble, hi, ↓reduceIte] using
    (tendsto_const_nhds (x := x i) (f := (atTop : Filter ℕ)))

omit [Fintype I] in
theorem tremble_support (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (i : I) (d : A s i) (h : 0 < (tremble x a H n i).mass d) :
    0 < (x i).mass d ∨ (i ∈ H ∧ d = a i) := by
  by_cases hi : i ∈ H
  · simp only [tremble, hi, ↓reduceIte] at h
    exact (blend_support _ _ _ _ h).imp_right (fun e => ⟨hi, e⟩)
  left
  simpa [tremble, hi] using h

theorem tremble_split (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (i : I) (hi : i ∉ H) (f : Joint A s → ℝ) :
    (joint (tremble x a (insert i H) n)).mean f =
      (n : ℝ)/(n+1) * (joint (tremble x a H n)).mean f +
      1/(n+1 : ℝ) * (joint (tremble (force x a {i}) a H n)).mean f := by
  let y := tremble x a (insert i H) n
  let v := tremble x a H n
  let w := tremble (force x a {i}) a H n
  have vj (j) (hj : j ≠ i) : v j = y j := by simp [v, y, tremble, hj]
  have wj (j) (hj : j ≠ i) : w j = y j := by simp [w, y, tremble, force, hj]
  have vi : v i = x i := by simp [v, tremble, hi]
  have wi : w i = Discounted.pure (a i) := by simp [w, tremble, hi, force]
  have yi : y i = blend (x i) (a i) n := by simp [y, tremble]
  rw [disintegrate i y, disintegrate i v, disintegrate i w]
  simp only [play_congr i vj, play_congr i wj, vi, wi, yi, blend, Law.mean,
    add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem tremble_factor (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (f : Joint A s → ℝ) (hz : ∀ K, K ⊂ H → (joint (force x a K)).mean f = 0) :
    (joint (tremble x a H n)).mean f =
      (1 / (n+1 : ℝ)) ^ H.card * (joint (force x a H)).mean f := by
  induction H using Finset.induction_on generalizing x with
  | empty =>
    have e : tremble x a ∅ n = force x a ∅ := by funext j; simp [tremble, force]
    simp [e]
  | @insert i H hi ih =>
    have hh := ssubset_insert hi
    have zero := ih x (fun K hk => hz K (hk.trans hh))
    rw [hz H hh, mul_zero] at zero
    have step := ih (force x a {i}) (fun K hk => by
      rw [force_insert]
      apply hz
      obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset hk
      refine ⟨insert_subset_insert i hk.1, fun h => ?_⟩
      rcases mem_insert.mp (h (mem_insert_of_mem hj)) with eq | he
      · exact hi (eq ▸ hj)
      exact hj' he)
    rw [tremble_split _ _ _ _ _ hi, zero, mul_zero, zero_add, step, force_insert,
      card_insert_of_notMem hi, pow_succ]
    ring
end

variable {G : Game A} {C : Finset S} {x : Mix A s} {a : Joint A s}
    {H : Finset I} {q : ℝ} {ρ : Law S}

/-- A fixed conditional distribution of the first departing transitions. -/
structure MinimalExit (G : Game A) (C : Finset S) (x : Mix A s)
    (a : Joint A s) (H : Finset I) (q : ℝ) (ρ : Law S) : Prop where
  active : H.Nonempty
  positive : 0 < q
  exit : G.Exit C (force x a H) q ρ
  stay : ∀ K, K ⊂ H → G.Stays C (force x a K)

theorem MinimalExit.scale (h : G.MinimalExit C x a H q ρ) (n : ℕ) :
    G.Exit C (tremble x a H n) ((1/(n+1 : ℝ))^H.card * q) ρ := by
  intro t
  rw [mul_assoc, ← h.exit t]
  by_cases ht : t ∈ C
  · simp [ht]
  simp only [ht, ↓reduceIte]
  apply tremble_factor x a H n (fun b => (G.move s b).mass t)
  intro K hk
  exact le_antisymm (le_of_not_gt fun hp => ht (h.stay K hk t hp))
    ((transition G (force x a K)).pos t)

#print axioms MinimalExit.scale
end UE.Game
