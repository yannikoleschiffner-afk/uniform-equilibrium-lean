import UniformEquilibrium.OnePlan

/-!
The manuscript's quantifiers, with one public plan, an explicit payoff range,
a strict upper cutoff below one, and arbitrary replacement of one player's
strategy. Setting R = 1 gives the normalized statement.
-/
noncomputable section
namespace UE.Game

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {R : ℝ}

private theorem stream_bound_of_reward
    (hr : ∀ s a i, |G.reward s a i| ≤ R) (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    |G.stream s σ i t| ≤ R := by
  suffices ∀ h u, |G.stage σ i t h u| ≤ R from this [] s
  induction t with
  | zero => intro h u; rw [stage]; exact Law.bound _ fun a => hr _ a _
  | succ n ih =>
    intro h u
    rw [stage]
    exact Law.bound _ fun a => Law.bound _ fun v => ih _ _

private theorem pass_iff_update (s : S) (σ : Profile A) (v : I → ℝ)
    (ε : ℝ) (eval : (ℕ → ℝ) → ℝ) :
    G.Pass s σ v ε eval ↔ ∀ i, |eval (G.stream s σ i) - v i| ≤ ε ∧
      ∀ τ : Strategy A i, eval (G.stream s (Function.update σ i τ) i) ≤
        eval (G.stream s σ i) + ε := by
  constructor
  · intro h i
    exact ⟨(h i).1, fun τ => (h i).2 _ fun j hj => Function.update_of_ne hj _ _⟩
  intro h i
  refine ⟨(h i).1, ?_⟩
  intro ρ hd
  have eq : Function.update σ i (ρ i) = ρ := by
    funext j
    by_cases hj : j = i
    · subst j; exact Function.update_self _ _ _
    exact (Function.update_of_ne hj _ _).trans (hd j hj).symm
  simpa only [eq] using (h i).2 (ρ i)

theorem articleTarget (hr : ∀ s a i, |G.reward s a i| ≤ R) :
    G.Uniform ↔ ∃ v : S → I → ℝ, (∀ s i, |v s i| ≤ R) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧
      ∀ s, (∀ n ≥ N, ∀ i, |avg (G.stream s σ i) n - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, avg (G.stream s (Function.update σ i τ) i) n ≤
          avg (G.stream s σ i) n + ε) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ i, |disc (G.stream s σ i) q - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, disc (G.stream s (Function.update σ i τ) i) q ≤
          disc (G.stream s σ i) q + ε) := by
  rw [G.onePlan]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v, ?_, ?_⟩
    · intro s i
      by_contra! h
      let e := (|v s i| - R) / 2
      have he : 0 < e := half_pos (sub_pos.mpr h)
      obtain ⟨σ,N,_,pn,_,_,ok⟩ := hv e he
      have a := ((ok s).1 N le_rfl i).1
      have b := avg_bound (G.stream_bound_of_reward hr s σ i) pn
      have c := abs_sub_le (v s i) (avg (G.stream s σ i) N) (0 : ℝ)
      rw [sub_zero, sub_zero, abs_sub_comm] at c
      unfold e at a
      linarith
    intro ε he
    obtain ⟨σ,N,q,pn,pq,uq,h⟩ := hv ε he
    refine ⟨σ,N,q/2,pn,half_pos pq,by linarith,fun s => ⟨?_,?_⟩⟩
    · exact fun n hn => (G.pass_iff_update s σ (v s) ε (fun u => avg u n)).mp ((h s).1 n hn)
    exact fun r pr lr => (G.pass_iff_update s σ (v s) ε (fun u => disc u r)).mp
      ((h s).2 r pr (lr.trans (half_le_self pq.le)))
  rintro ⟨v,_,hv⟩
  refine ⟨v,fun ε he => ?_⟩
  obtain ⟨σ,N,q,pn,pq,uq,h⟩ := hv ε he
  refine ⟨σ,N,q,pn,pq,uq.le,fun s => ⟨?_,?_⟩⟩
  · exact fun n hn => (G.pass_iff_update _ _ _ _ _).mpr ((h s).1 n hn)
  exact fun r pr lr => (G.pass_iff_update _ _ _ _ _).mpr ((h s).2 r pr lr)

#print axioms articleTarget
end UE.Game
