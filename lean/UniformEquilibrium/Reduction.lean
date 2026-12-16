import UniformEquilibrium.Abel
import UniformEquilibrium.Game

/-! Statewise long-horizon certificates are equivalent to the full target.
The choice of the reference payoff may depend on the tolerance in the
certificate. It is fixed in the conclusion. -/
noncomputable section
namespace UE
open Filter Topology Finset
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

theorem avg_constant (c : ℝ) {n : ℕ} (hn : 0 < n) :
    avg (fun _ => c) n = c := by
  rw [avg, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast hn.ne'

theorem avg_bound {u : ℕ → ℝ} {B : ℝ} (hb : ∀ t, |u t| ≤ B)
    {n : ℕ} (hn : 0 < n) : |avg u n| ≤ B := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [avg, abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm B]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range n) (fun t _ => hb t))

namespace Game
variable (G : Game A)

/-- A single evaluation at a single publicly observed initial state. -/
def Pass (s : S) (σ : Profile A) (v : I → ℝ) (ε : ℝ) (eval : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ i, |eval (G.stream s σ i) - v i| ≤ ε ∧
    ∀ τ, Deviation σ τ i → eval (G.stream s τ i) ≤ eval (G.stream s σ i) + ε

/-- A public choice of profile at the initial state is one contingent plan.
The two cutoffs are common to all states, players and deviations. -/
def Uniform : Prop :=
  ∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ (σ : S → Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s, (∀ n ≥ N, G.Pass s (σ s) (v s) ε (fun u => avg u n)) ∧
           (∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s (σ s) (v s) ε (fun u => disc u q))

/-- The two comparison inequalities needed at a single initial state. -/
def Anchor (s : S) (v : I → ℝ) (e : ℝ) : Prop :=
  ∃ (σ : Profile A) (N : ℕ), 0 < N ∧ ∀ n ≥ N, ∀ i,
    v i ≤ avg (G.stream s σ i) n + e ∧
    ∀ τ, Deviation σ τ i → avg (G.stream s τ i) n ≤ v i + e

def Statewise (s : S) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ v : I → ℝ, (∀ i, |v i| ≤ G.B) ∧ G.Anchor s v e

theorem fixed_target {s : S} (h : G.Statewise s) :
    ∃ v : I → ℝ, (∀ i, |v i| ≤ G.B) ∧ ∀ e : ℝ, 0 < e → G.Anchor s v e := by
  let d : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have pd (k) : 0 < d k := by unfold d; positivity
  choose v bv ok using fun k => h (d k) (pd k)
  let box : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Icc (-G.B) G.B)
  have compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have mem (k) : v k ∈ box := fun i _ => abs_le.mp (bv k i)
  obtain ⟨w, hw, φ, strict, lim⟩ := compact.tendsto_subseq mem
  refine ⟨w, fun i => abs_le.mpr (hw i (Set.mem_univ _)), ?_⟩
  intro e he
  have half := half_pos he
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sm := (hd.comp strict.tendsto_atTop).eventually (gt_mem_nhds half)
  have near : ∀ᶠ k in atTop, ∀ i, |v (φ k) i - w i| < e / 2 := by
    refine eventually_all.mpr fun i => ?_
    simpa only [Function.comp_apply, Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp lim i) _ half)
  obtain ⟨k, hk, close⟩ := (sm.and near).exists
  change d (φ k) < e / 2 at hk
  obtain ⟨σ, N, pn, works⟩ := ok (φ k)
  refine ⟨σ, N, pn, fun n hn i => ?_⟩
  obtain ⟨lo, hi⟩ := works n hn i
  obtain ⟨left, right⟩ := abs_lt.mp (close i)
  exact ⟨by linarith only [hk, lo, left],
    fun τ hτ => by linarith only [hi τ hτ, hk, right]⟩

theorem of_statewise (h : ∀ s, G.Statewise s) : G.Uniform := by
  choose v bv fixed using fun s => G.fixed_target (h s)
  refine ⟨v, fun ε pos => ?_⟩
  let e := ε / 4
  have pe : 0 < e := by unfold e; positivity
  have four : 4 * e = ε := by unfold e; ring
  choose σ cutoff pc ok using fun s => fixed s e pe
  let N := max 1 (univ.sup cutoff)
  have pn : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have mx (s : S) : cutoff s ≤ N :=
    (le_sup (f := cutoff) (mem_univ s)).trans (le_max_right _ _)
  obtain ⟨q₀, pq, uq, ab⟩ := abel G.nonneg N pe
  refine ⟨σ, N, q₀, pn, pq, uq, fun s => ⟨?_, ?_⟩⟩
  · intro n hn i
    obtain ⟨lo, hi⟩ := ok s n ((mx s).trans hn) i
    have self := hi (σ s) (fun _ _ => rfl)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun τ ht => by linarith [hi τ ht]⟩
  · intro q hq hq₀ i
    have const := disc_const (v s i) hq (hq₀.trans uq)
    have lo := ab (fun _ => v s i) (G.stream s (σ s) i)
      (fun _ => bv s i) (G.stream_bound s (σ s) i)
      (fun n hn => by
        rw [avg_constant _ (pn.trans_le hn)]
        exact (ok s n ((mx s).trans hn) i).1) q hq hq₀
    rw [const] at lo
    have hi (τ : Profile A) (ht : Deviation (σ s) τ i) :
        disc (G.stream s τ i) q ≤ v s i + 2 * e := by
      rw [← const]
      exact ab _ (fun _ => v s i) (G.stream_bound s τ i) (fun _ => bv s i)
        (fun n hn => by
          rw [avg_constant _ (pn.trans_le hn)]
          exact (ok s n ((mx s).trans hn) i).2 τ ht) q hq hq₀
    have self := hi (σ s) (fun _ _ => rfl)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun τ ht => by linarith [hi τ ht]⟩

theorem uniform_iff_statewise : G.Uniform ↔ ∀ s, G.Statewise s := by
  refine ⟨?_, G.of_statewise⟩
  rintro ⟨v, hv⟩ s e he
  obtain ⟨σ, N, _, pn, _, _, ok⟩ := hv (e / 3) (by positivity)
  refine ⟨fun i => avg (G.stream s (σ s) i) N,
    fun i => avg_bound (G.stream_bound s (σ s) i) pn, σ s, N, pn, fun n hn i => ?_⟩
  obtain ⟨lo, hi⟩ := abs_le.mp ((ok s).1 N le_rfl i).1
  obtain ⟨a, b⟩ := abs_le.mp ((ok s).1 n hn i).1
  exact ⟨by linarith, fun τ ht => by linarith [((ok s).1 n hn i).2 τ ht]⟩

/-- The general theorem as a proposition. It is proved as `UE.main` in `Existence.lean`. -/
def Target : Prop := ∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S]
  [Nonempty I] [Nonempty S] (A : S → I → Type)
  [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] (G : Game A), G.Uniform

#print axioms uniform_iff_statewise
end Game
end UE
