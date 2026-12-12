import UniformEquilibrium.DiscountedVariation

/-! The two uniform guarantees for average and geometric evaluations,
with a common range for all initial states and all opponents. -/
noncomputable section
namespace UE.Discounted
open Filter Finset Topology
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {i : I} {m : S → ℝ}

theorem Slow.bound (h : Slow G i m) (s : S) : |m s| ≤ G.B := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨C⟩ := h.control he
  have hn := C.near 0 s
  rw [abs_sub_comm] at hn
  have hb := abs_le.mp (value_bound G i (C.D.pos 0) s)
  exact abs_le.mpr ⟨by linarith only [hb.1, (abs_le.mp hn).1], by linarith only [hb.2, (abs_le.mp hn).2]⟩

/-- One common horizon and discount cutoff for a cap and the responses
against all prescribed opponents. These use the same strategy for both
types of evaluation. -/
def Both (G : Game A) (i : I) (m : S → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
    (∀ τ, Deviation σ τ i → ∀ s,
      (∀ n ≥ N, avg (G.stream s τ i) n ≤ m s + e) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → disc (G.stream s τ i) q ≤ m s + e)) ∧
    (∀ π : Profile A, ∃ τ, Deviation π τ i ∧ ∀ s,
      (∀ n ≥ N, m s - e ≤ avg (G.stream s τ i) n) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → m s - e ≤ disc (G.stream s τ i) q))

theorem Slow.both (h : Slow G i m) : Both G i m := by
  intro e he
  have hp := half_pos he
  obtain ⟨σ, N, hi, lo⟩ := h.uniform hp
  let M := max 1 N
  have pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have cut : N ≤ M := le_max_right _ _
  obtain ⟨q₀, pq, uq, ab⟩ := abel G.nonneg M hp
  refine ⟨σ, M, q₀, pos, pq, uq, ?_, ?_⟩
  · intro τ hd s
    refine ⟨fun n hn => by linarith only [hi τ hd s n (cut.trans hn), he], ?_⟩
    intro q hq hq₀
    have hh := ab (G.stream s τ i) (fun _ => m s) (G.stream_bound s τ i)
      (fun _ => h.bound s) (fun n hn => by
        rw [avg_constant _ (pos.trans_le hn)]
        exact hi τ hd s n (cut.trans hn)) q hq hq₀
    rw [disc_const _ hq (hq₀.trans uq)] at hh
    linarith only [hh]
  · intro π
    obtain ⟨τ, hd, ht⟩ := lo π
    refine ⟨τ, hd, fun s => ⟨fun n hn => by linarith only [ht s n (cut.trans hn), he], ?_⟩⟩
    intro q hq hq₀
    have hl := ab (fun _ => m s) (G.stream s τ i) (fun _ => h.bound s)
      (G.stream_bound s τ i) (fun n hn => by
        rw [avg_constant _ (pos.trans_le hn)]
        exact sub_le_iff_le_add.mp (ht s n (cut.trans hn))) q hq hq₀
    rw [disc_const _ hq (hq₀.trans uq)] at hl
    linarith only [hl]

#print axioms Slow.both
end UE.Discounted
