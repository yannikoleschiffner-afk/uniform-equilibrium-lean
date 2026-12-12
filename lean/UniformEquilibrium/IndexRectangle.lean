import UniformEquilibrium.Index

/-! A rectangle on which the best-response sets are constant has index one.
Linear interpolation to constant scores preserves the rectangle. Every equilibrium
outside it admits an outside best response, a closed obstruction along the homotopy. -/
noncomputable section
namespace UE.Index
open Filter Topology Discounted
open scoped Classical
variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {D : ∀ i, Finset (A s i)}

def rectangle (D : ∀ i, Finset (A s i)) : Set (Mix A s) :=
  {x | ∀ i d, 0 < (x i).mass d → d ∈ D i}

omit [Fintype I] [∀ s i, Nonempty (A s i)] in
theorem rectangle_closed (D : ∀ i, Finset (A s i)) : IsClosed (rectangle D) := by
  have eq : rectangle D = ⋂ i, ⋂ d ∉ D i, {x : Mix A s | (x i).mass d ≤ 0} := by
    ext x
    simp only [rectangle, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i d hd => le_of_not_gt fun hh => hd (h i d hh),
      fun h i d hd => by_contra fun hn => hd.not_ge (h i d hn)⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_le ((continuous_mass d).comp (continuous_apply i)) continuous_const

theorem rectangle_complement {P : Type} [TopologicalSpace P] {F : P → Score A s}
    (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (hbest : ∀ p x, x ∈ rectangle D → ∀ i d, (∀ b, F p x i b ≤ F p x i d) → d ∈ D i) :
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} := by
  have eq : {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} =
      {q : P × Mix A s | nash (F q.1) q.2 = q.2} ∩
        ⋃ i, ⋃ d ∉ D i, ⋂ b, {q : P × Mix A s | F q.1 q.2 i b ≤ F q.1 q.2 i d} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, nash_iff]
    constructor
    · rintro ⟨hx, hn⟩
      change ¬ ∀ i d, 0 < (q.2 i).mass d → d ∈ D i at hn
      push Not at hn
      obtain ⟨i,d,hd,hn⟩ := hn
      exact ⟨hx, i,d,hn,hx i d hd⟩
    rintro ⟨hx, i,d,hn,hd⟩
    exact ⟨hx, fun hr => hn (hbest _ _ hr i d hd)⟩
  rw [eq]
  refine (isClosed_eq (continuous_nash (g := fun q : P × Mix A s => F q.1)
    continuous_snd hc) continuous_snd).inter ?_
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun _ => isClosed_iInter fun b =>
      isClosed_le ((continuous_apply b).comp ((continuous_apply i).comp hc))
        ((continuous_apply d).comp ((continuous_apply i).comp hc))

theorem rectangle_index (hg : Continuous g) (hne : ∀ i, (D i).Nonempty)
    (hbest : ∀ x ∈ rectangle D, ∀ i d, d ∈ D i ↔ ∀ b, g x i b ≤ g x i d) :
    Isolated g (rectangle D) ∧ ind g (rectangle D) = 1 := by
  let P := Set.Icc (0 : ℝ) 1
  let p₀ : P := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let p₁ : P := ⟨1,⟨zero_le_one,le_rfl⟩⟩
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let k (i : I) (d : A s i) : ℝ := if d ∈ D i then 1 else 0
  let F : P → Score A s := fun p x i d => (1-p.val) * g x i d + p.val * k i d
  have hc : Continuous (fun q : P × Mix A s => F q.1 q.2) := by
    have cp : Continuous (fun q : P × Mix A s => q.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    exact continuous_pi fun i => continuous_pi fun d =>
      ((continuous_const.sub cp).mul ((continuous_apply d).comp
        ((continuous_apply i).comp (hg.comp continuous_snd)))).add (cp.mul continuous_const)
  have he (p : P) : rectangle D ⊆ eqSet (F p) := by
    intro x hx i d hd b
    have hd' := hx i d hd
    exact add_le_add (mul_le_mul_of_nonneg_left ((hbest x hx i d).mp hd' b)
      (sub_nonneg.mpr p.property.2)) (mul_le_mul_of_nonneg_left
        (show k i b ≤ k i d by simp only [k, ite_eq_left hd']; split <;> norm_num) p.property.1)
  have hclosed : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} := by
    apply rectangle_complement hc
    intro p x hx i d hd
    by_contra hn
    obtain ⟨b,hb⟩ := hne i
    have lt : g x i d < g x i b := by
      by_contra! h
      exact hn ((hbest x hx i d).mpr (fun e => ((hbest x hx i b).mp hb e).trans h))
    have bad := hd b
    simp only [F, k, ite_eq_left hb, ite_eq_right hn, mul_one, mul_zero] at bad
    rcases p.property.2.eq_or_lt with h | h
    · rw [h] at bad
      linarith
    have hlt := mul_lt_mul_of_pos_left lt (sub_pos.mpr h)
    linarith only [bad,hlt,p.property.1]
  have atZero : F p₀ = g := by funext x i d; simp [F,p₀]
  have atOne : eqSet (F p₁) = rectangle D := by
    refine Set.Subset.antisymm ?_ (he _)
    intro x hx i d hd
    obtain ⟨b,hb⟩ := hne i
    by_contra hn
    have hh := hx i d hd b
    norm_num [F,p₁,k,hb,hn] at hh
  rw [← atZero]
  refine ⟨⟨he _,rectangle_closed D, ?_⟩, ?_⟩
  · have cp : Continuous (fun x : Mix A s => (p₀,x)) := continuous_const.prodMk continuous_id
    exact hclosed.preimage cp
  · rw [ind_constant (G := F) (B := fun _ => rectangle D) hc he
      ((rectangle_closed D).preimage continuous_snd) hclosed p₀ p₁, ← atOne]
    exact ind_all (hc.comp (continuous_const.prodMk continuous_id))

#print axioms rectangle_index
end UE.Index
