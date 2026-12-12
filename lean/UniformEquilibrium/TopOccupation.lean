import UniformEquilibrium.TopAggregate

/-! A communicating family of stable score zeroes satisfying the
fixed-cutoff loss and comparison tests supports a uniform equilibrium.
The perturbation uses a deterministic finite averaging window n+1 and
a reciprocal reward weight 1/(n+1), chosen on the same scale. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

namespace Rows
variable (R : Rows G m c C)

omit [∀ s i, Nonempty (A s i)] in
theorem tolerance {e : ℝ} (he : 0 < e) :
    ∃ u : ℝ, 0 < u ∧ R.L * (2+2*R.K) * u ≤ R.d ∧
      ∀ i, R.L * (2+2*G.B) * u ≤ R.l i * e ^ 2 := by
  have sm (k b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, k * scale n ≤ b :=
    (scale_limit.const_mul k).eventually (ge_mem_nhds (by simpa using hb : k * 0 < b))
  have ok : ∀ᶠ n in atTop, ∀ i, R.L * (2+2*G.B) * scale n ≤ R.l i * e^2 :=
    eventually_all.mpr fun i => sm _ _ (mul_pos (R.pos i) (sq_pos_of_pos he))
  obtain ⟨n,h,h'⟩ := (ok.and (sm (R.L * (2+2*R.K)) _ R.dpos)).exists
  exact ⟨scale n,scale_pos n,h',h⟩

include R in
theorem approximate (hm : Converges G m) (r : S) (hr : r ∈ C)
    (e : ℝ) (he : 0 < e) : ∃ X π, Approx G m c C X π e := by
  have he' : 0 < e/4 := by positivity
  obtain ⟨u,hu,hs,hb⟩ := R.tolerance he
  obtain ⟨n,⟨X,hX⟩,hbi,ha,hδ⟩ := ((R.fixed r hm he').and
    ((bias_small G C r c m hm R.bounded hu).and
    ((adjustment_small G C r c m hm R.bounded hu).and
      (scale_limit.eventually (ge_mem_nhds he'))))).exists
  let π := visits G C r X n
  have hp := visits_support G C r X hr n
  have ex (s : S) (hc : s ∈ C) := (hX s hc).1.1
  have agg := R.aggregate r hm hr hu (fun s hc => (hX s hc).2.1)
    (fun s hc => (hX s hc).1.2.2.1)
    (fun s hc => (hX s hc).1.2.2.2 (hX s hc).2.2) (hbi X) (ha X) hs
  refine ⟨X,π,hp,fun s hc => (ex s hc).trans (by linarith),?_,?_,?_⟩
  · intro s hc i d
    exact ((hX s hc).1.2.1 i d).trans (by linarith)
  · intro f B hB hf
    have low : π.mean (fun s => hazard G C (X s)) ≤ e / 4 :=
      (π.mono_support (fun s ht => ex s (hp s ht))).trans (π.const _).le
    have small : 2 * (scale n + π.mean (fun s => hazard G C (X s))) ≤ e := by
      linarith only [low,hδ]
    refine (visits_bound G C r X n f B hf).trans ?_
    have h := mul_le_mul_of_nonneg_left small hB
    rw [← mul_assoc,mul_comm B 2] at h
    exact h
  · intro i
    have sq := le_of_mul_le_mul_left ((agg i).trans (hb i)) (R.pos i)
    have sh := (sq_le_sq.mp sq).trans_eq (abs_of_pos he)
    have h : c i - π.mean (reward G X i) ≤ e :=
      (le_max_right _ _).trans (le_of_abs_le sh)
    exact sub_le_iff_le_add'.mp h

include R in
theorem occupation (hm : Converges G m) (hc : C.Nonempty) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  obtain ⟨r,hr⟩ := hc
  obtain ⟨X,π,h⟩ := limit (R.approximate hm r hr)
  exact exact_occupation X π R.common R.connect h

include R in
theorem statewise (hm : Converges G m) (cap : G.Cap m) (s : S) (hs : s ∈ C) :
    G.Statewise s := by
  obtain ⟨b,_,⟨O⟩⟩ := R.occupation hm ⟨s,hs⟩
  exact O.statewise cap s hs

include R in
theorem implementation (hm : Converges G m) (cap : G.Cap m) (hc : C.Nonempty) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s ∈ C, (∀ n ≥ N, G.Pass s σ b ε (fun u => avg u n)) ∧
        ∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s σ b ε (fun u => disc u q) := by
  obtain ⟨b,hb,⟨O⟩⟩ := R.occupation hm hc
  exact ⟨b,hb,O.implementation cap⟩

#print axioms occupation
#print axioms statewise
#print axioms implementation
end Rows
end UE.Game.Top
