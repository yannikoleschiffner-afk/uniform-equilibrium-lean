import UniformEquilibrium.TopGuardianResidual

/-! A product prescription on the top class has nonnegative residuals
for every sufficiently small positive discount. Each retained corner,
including corners absent from the prescription, gives a safe arc. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

def residual (G : Game A) (γ : ℝ) (s : S) (i : I) (a : Joint A s) :=
  payoff G i γ (value G i γ) s a - (1+γ) * value G i γ s

theorem residual_limit (hm : Converges G m) (hs : m s = c) (i : I) (a : Joint A s) :
    Tendsto (fun γ => residual G γ s i a) (𝓝[>] 0) (𝓝 (reference G m c s i a)) := by
  have hz : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw := tendsto_pi_nhds.mp (hm i)
  have ht : Tendsto (fun γ => (G.move s a).mean (value G i γ)) (𝓝[>] 0)
      (𝓝 ((G.move s a).mean (fun t => m t i))) :=
    tendsto_finsetSum _ fun t _ => (hw t).const_mul _
  simpa only [zero_mul,zero_add,add_zero,one_mul,residual,payoff,hs,reference]
    using ((hz.mul_const (G.reward s a i)).add ht).sub ((hz.const_add 1).mul (hw s))

theorem residual_best {γ : ℝ} (hγ : 0 < γ) (i : I) (z : Mix A s) :
    ∃ d, 0 ≤ (play i z d).mean (residual G γ s i) := by
  obtain ⟨d,hd⟩ := (value_row G i hγ s).2 z
  exact ⟨d,by unfold residual; rw [Law.sub,Law.const]; exact sub_nonneg.mpr hd⟩

def Prepared (G : Game A) (m : S → I → ℝ) (C : Finset S)
    (γ : ℝ) (s : S) (x : Mix A s) :=
  Good G m C 0 s x ∧ ∀ i, 0 ≤ (joint x).mean (residual G γ s i)

theorem prepare (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∃ X : Table A, ∀ t ∈ C, Prepared G m C γ t (X t) := by
  suffices hh : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ t, ∃ x, t ∈ C → Prepared G m C γ t x by
    exact hh.mono fun _ h => Classical.axiomOfChoice h
  refine eventually_all.mpr fun t => ?_
  by_cases ht : t ∈ C
  · obtain ⟨R⟩ := rows t ht
    obtain ⟨δ,hδ,sel⟩ := R.selection hc ht
    have close : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ i a,
        |residual G γ t i a - reference G m c t i a| ≤ δ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
      simpa only [Real.dist_eq] using
        (residual_limit hm (hc t ht) i a).eventually (Metric.closedBall_mem_nhds _ hδ)
    filter_upwards [close, self_mem_nhdsWithin] with γ h hγ
    obtain ⟨x,_,hg,hv⟩ := sel _ (residual_best hγ) h
    exact ⟨_,fun _ => ⟨hg,hv⟩⟩
  exact Eventually.of_forall fun _ => ⟨fun i => Discounted.pure (Classical.arbitrary (A t i)),
    fun h => (ht h).elim⟩

def Edge (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (s t : S) :=
  s ∈ C ∧ ∃ (R : Row G m c C s) (d : A s R.k), d ∈ R.D ∧
    0 < (G.move s (Function.update R.a R.k d)).mass t

theorem Edge.safe (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    {t : S} (e : Edge G m c C s t) : SafeEdge G m C s t := by
  obtain ⟨hs,R,d,hd,ht⟩ := e
  obtain ⟨δ,hδ,sel⟩ := R.selection hc hs
  have hr (i : I) (z : Mix A s) : ∃ a, 0 ≤ (play i z a).mean (reference G m c s i) := by
    obtain ⟨a,ha⟩ := (row_of_tendsto G i (hm i) s).2 z
    rw [hc _ hs] at ha
    exact ⟨a,by unfold reference; rw [Law.sub,Law.const]; exact sub_nonneg.mpr ha⟩
  obtain ⟨x,hi,hg,_⟩ := sel _ hr (fun i a => by rw [sub_self,abs_zero]; exact hδ.le)
  refine ⟨hs,R.stay d hd t ht,_,_,hg,ht,?_⟩
  intro z hz
  have he : z = Function.update R.a R.k (z R.k) := by
    funext j
    by_cases hj : j = R.k
    · subst j
      rw [Function.update_self]
    rw [Function.update_of_ne hj]
    rcases hz j with hp | ha
    · rw [baseline_other _ _ _ _ hj] at hp
      by_contra hn
      simp [Discounted.pure,hn] at hp
    rwa [Function.update_of_ne hj] at ha
  have hd' : z R.k ∈ R.D := by
    rcases hz R.k with hp | ha
    · rw [baseline_own] at hp
      exact hi _ hp
    rwa [ha,Function.update_self]
  exact he.symm ▸ R.stay _ hd'

#print axioms prepare
#print axioms Edge.safe
end UE.Game.Guardian
