import UniformEquilibrium.Index
import UniformEquilibrium.IndexProduct
import UniformEquilibrium.TopRobust

/-! Simultaneous perturbation of isolated score equilibria. Each local
index is computed in the original player-action space. The perturbed
scores may depend on the entire table of independent mixed actions. -/
noncomputable section
namespace UE.Index
open Filter Topology Discounted
open scoped Classical
variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}

def shift (g : Score A s) (b : ∀ i, A s i → ℝ) : Score A s :=
  fun x => g x + b

/-- Uniform in the original profile, via compactness of the product of
the mixed-action simplexes. -/
theorem nash_stable {g : Score A s} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Mix A s, ∀ b : ∀ i, A s i → ℝ,
      (∀ i d, |b i d| ≤ η) →
      ‖embed (nash (shift g b) x) - embed (nash g x)‖ < r := by
  let B := ∀ i, A s i → ℝ
  let F (p : B × Mix A s) := embed (nash (shift g p.1) p.2) - embed (nash g p.2)
  have hc : Continuous F :=
    (continuous_embed.comp (continuous_nash (g := fun p : B × Mix A s => shift g p.1)
      continuous_snd ((hg.comp continuous_snd).add continuous_fst))).sub
      (continuous_embed.comp (continuous_nash (g := fun _ => g)
        continuous_snd (hg.comp continuous_snd)))
  have he : ∀ᶠ b : B in 𝓝 0, ∀ x ∈ (Set.univ : Set (Mix A s)), ‖F (b,x)‖ < r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := fun b x => ‖F (b,x)‖ < r) ?_
    intro x _
    have eq : shift g 0 = g := by funext x; exact add_zero _
    exact hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa [F, eq] using hr))
  obtain ⟨δ, hp, ok⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ / 2, half_pos hp, fun x b hb => ok (y := b) ?_ x (Set.mem_univ _)⟩
  rw [dist_zero_right]
  exact (pi_norm_lt_iff hp).mpr fun i => (pi_norm_lt_iff hp).mpr fun d => by
    rw [Real.norm_eq_abs]
    exact (hb i d).trans_lt (half_lt_self hp)

theorem isolate_inside {g : Score A s} {Z U : Set (Mix A s)}
    (hz : Isolated g Z) (hu : ∀ x ∈ Z, U ∈ 𝓝 x) :
    ∃ O, Isolates g Z O ∧ ∀ z ∈ O, retract z ∈ U := by
  obtain ⟨O, ho⟩ := exists_isolates hz
  let V := O ∩ retract ⁻¹' interior U
  have inside (x) (hx : x ∈ Z) : embed x ∈ V := by
    refine ⟨ho.inside x hx, ?_⟩
    rw [Set.mem_preimage, retract_embed]
    exact mem_interior_iff_mem_nhds.mpr (hu x hx)
  exact ⟨V, ho.shrink (ho.opened.inter (isOpen_interior.preimage continuous_retract))
    Set.inter_subset_left inside, fun _ h => interior_subset h.2⟩

variable [Fintype S] {g : ∀ s, Score A s} {Z : ∀ s, Set (Mix A s)}

private def table (z : ∀ s, Space A s) : ∀ s, Mix A s := fun s => retract (z s)

omit [Fintype S] in
private theorem continuous_table : Continuous (table (A := A)) :=
  continuous_pi fun s => continuous_retract.comp (continuous_apply s)

omit [Fintype S] in
private theorem continuous_shift_residual {s : S} {g : Score A s}
    {B : Type} [TopologicalSpace B] {z : B → Space A s} {b : B → ∀ i, A s i → ℝ}
    (hg : Continuous g) (hz : Continuous z) (hb : Continuous b) :
    Continuous (fun t => residual (shift g (b t)) (z t)) := by
  have hn := continuous_nash (g := fun t => shift g (b t))
    (x := fun t => retract (z t)) (continuous_retract.comp hz)
    ((hg.comp (continuous_retract.comp hz)).add hb)
  exact hz.sub (continuous_embed.comp hn)

private theorem robust_all (hg : ∀ s, Continuous (g s)) (hz : ∀ s, Isolated (g s) (Z s))
    (hi : ∀ s, ind (g s) (Z s) ≠ 0)
    (U : ∀ s, Set (Mix A s)) (hu : ∀ s, ∀ x ∈ Z s, U s ∈ 𝓝 x) :
    ∃ η : ℝ, 0 < η ∧ ∀ Δ : (∀ s, Mix A s) → ∀ s i, A s i → ℝ,
      (∀ s i d, Continuous (fun X => Δ X s i d)) →
      (∀ X s i d, |Δ X s i d| ≤ η) →
      ∃ X : ∀ s, Mix A s, ∀ s, X s ∈ U s ∧
        ∀ i, Best (X s i) (fun d => g s (X s) i d + Δ X s i d) := by
  choose O ho hin using fun s => isolate_inside (hz s) (hu s)
  let f (s : S) := residual (g s)
  have nonzero (s : S) : degree (f s) (O s) ≠ 0 := (ind_eq (hg s) (ho s)) ▸ hi s
  obtain ⟨r, hr, stable⟩ := product_stable (d := dim A) (f := f) (O := O)
    (fun s => continuous_residual (hg s)) (fun s => (ho s).opened)
    (fun s => bounded_box.subset (ho s).bounded) (fun s => (ho s).avoids) nonzero
  choose δ hp close using fun s => nash_stable (hg s) hr
  have tail : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ s, η ≤ δ s := by
    refine eventually_all.mpr fun s => ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hp s))] with η hη
    exact le_of_lt hη
  obtain ⟨η, le, pe⟩ := (tail.and self_mem_nhdsWithin).exists
  refine ⟨η, pe, fun Δ hc hb => ?_⟩
  let H (z : Blocks (dim A)) (s : S) := residual (shift (g s) (Δ (table z) s)) (z s)
  have cont : Continuous H := by
    refine continuous_pi fun s => ?_
    have hd : Continuous (fun z : Blocks (dim A) => Δ (table z) s) :=
      continuous_pi fun i => continuous_pi fun d => (hc s i d).comp continuous_table
    exact continuous_shift_residual (z := fun z : Blocks (dim A) => z s)
      (hg s) (continuous_apply s) hd
  have near (z : Blocks (dim A)) : ‖H z - productMap f z‖ < r := by
    refine (pi_norm_lt_iff hr).mpr fun s => ?_
    simp only [H, productMap, f, residual, Pi.sub_apply, sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    exact close s (retract (z s)) (Δ (table z) s) fun i d =>
      (hb (table z) s i d).trans (le s)
  obtain ⟨z, hz', eq⟩ := stable H cont (fun z _ => near z)
  refine ⟨table z, fun s => ⟨hin s (z s) (hz' s (Set.mem_univ _)), ?_⟩⟩
  have he : residual (shift (g s) (Δ (table z) s)) (z s) = 0 := congrFun eq s
  obtain ⟨x, hx, ex⟩ := (residual_zero _ _).mp he
  have et : x = table z s := by
    change x = retract (z s)
    rw [← ex, retract_embed]
  rw [et] at hx
  exact hx

/-- Simultaneous persistence on a selected set of states, with no
restrictions on the score data at other states. -/
theorem robust (C : Finset S) (hg : ∀ s ∈ C, Continuous (g s))
    (hz : ∀ s ∈ C, Isolated (g s) (Z s)) (hi : ∀ s ∈ C, ind (g s) (Z s) ≠ 0) :
    Game.Top.Robust C g Z := by
  intro U hu
  let f (s : S) : Score A s := if s ∈ C then g s else 0
  let T (s : S) := if s ∈ C then Z s else eqSet (f s)
  let V (s : S) := if s ∈ C then U s else Set.univ
  have hc (s : S) : Continuous (f s) := by
    by_cases h : s ∈ C
    · simpa only [f, ite_eq_left h] using hg s h
    · simp only [f, ite_eq_right h]
      exact continuous_const
  have hs (s : S) : Isolated (f s) (T s) := by
    by_cases h : s ∈ C
    · simpa only [f, T, ite_eq_left h] using hz s h
    · simp only [T, ite_eq_right h]
      exact ⟨subset_rfl, isClosed_eqSet (hc s), by simp⟩
  have hn (s : S) : ind (f s) (T s) ≠ 0 := by
    by_cases h : s ∈ C
    · simpa only [f, T, ite_eq_left h] using hi s h
    · simp only [T, ite_eq_right h, ind_all (hc s)]
      exact one_ne_zero
  have hv (s : S) : ∀ x ∈ T s, V s ∈ 𝓝 x := by
    by_cases h : s ∈ C
    · simpa only [V, T, ite_eq_left h] using hu s h
    · simp [V, h]
  obtain ⟨η, hp, ok⟩ := robust_all hc hs hn V hv
  refine ⟨η, hp, fun Δ hd hb => ?_⟩
  obtain ⟨X, hX⟩ := ok Δ hd hb
  exact ⟨X, fun s h => by simpa only [f, V, ite_eq_left h] using hX s⟩

#print axioms robust
end UE.Index
