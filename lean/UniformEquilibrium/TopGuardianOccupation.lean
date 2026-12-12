import UniformEquilibrium.TopGuardianDiscount

/-! Average the residual inequality for a time long compared with the
discount horizon. Taking a limit yields an invariant occupation that
dominates the common punishment vector. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem aggregate {γ : ℝ} {X : Table A} {π : Law S} (sup : ∀ s, 0 < π.mass s → s ∈ C)
    (pr : ∀ s ∈ C, Prepared G m C γ s (X s)) (i : I) :
    (1+γ) * π.mean (value G i γ) ≤ γ * π.mean (Top.reward G X i) +
      π.mean (next G X (value G i γ)) := by
  rw [← Law.smul, ← Law.smul, ← Law.add]
  refine π.mono_support fun s hs => ?_
  have h := (pr s (sup s hs)).2 i
  unfold residual payoff at h
  rw [Law.sub,Law.const,Law.add,Law.smul,← transition_mean] at h
  exact sub_nonneg.mp h

theorem approximate (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) (hn : C.Nonempty)
    (e : ℝ) (he : 0 < e) : ∃ X π, Approx G m c C X π e := by
  obtain ⟨r,hr⟩ := hn
  have clo : ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ i t, |value G i γ t - m t i| ≤ e/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
    simpa only [Real.dist_eq] using (tendsto_pi_nhds.mp (hm i) t).eventually
      (Metric.closedBall_mem_nhds _ (by positivity : 0 < e / 2))
  have pos : ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 < γ := self_mem_nhdsWithin
  obtain ⟨γ,hγ,close,X,hX⟩ := (pos.and (clo.and (prepare hm hc rows))).exists
  have sm (k b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, k * scale n ≤ b :=
    (scale_limit.const_mul k).eventually (ge_mem_nhds (by simpa using hb : k * 0 < b))
  obtain ⟨n,hbal,hval⟩ := ((sm 2 e he).and (sm (2*G.B) (γ*e/2) (by positivity))).exists
  let π := visits G C r X n
  have hp := visits_support G C r X hr n
  have hz (t : S) (ht : t ∈ C) := hazard_zero (hX t ht).1.2
  have zero : π.mean (fun t => hazard G C (X t)) = 0 :=
    (π.congr_support fun t ht => hz t (hp t ht)).trans (π.const _)
  have bd (f : S → ℝ) (R : ℝ) (hf : ∀ t, |f t| ≤ R) :
      |π.mean (next G X f) - π.mean f| ≤ 2 * R * scale n := by
    have hh := visits_bound G C r X n f R hf
    rw [zero,add_zero] at hh
    exact hh
  refine ⟨X,π,hp,fun t ht => (hz t ht).le.trans he.le,?_,?_,?_⟩
  · intro s hs i d
    exact ((hX s hs).1.1 i d).trans (add_le_add_right he.le _)
  · intro f R hR hf
    exact (bd f R hf).trans (by linarith only [mul_le_mul_of_nonneg_left hbal hR])
  · intro i
    have lo : c i - e/2 ≤ π.mean (value G i γ) := by
      refine (π.const _).symm.le.trans (π.mono_support ?_)
      intro s hs
      have hh := (abs_le.mp (close i s)).1
      rw [hc _ (hp s hs)] at hh
      linarith only [hh]
    have hi := (abs_le.mp ((bd _ _ (value_bound G i hγ)).trans hval)).2
    apply le_of_mul_le_mul_left _ hγ
    linarith only [hi,mul_le_mul_of_nonneg_left lo hγ.le,aggregate hp hX i]

theorem occupation (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) (hn : C.Nonempty)
    (connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Edge G m c C) s t) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  obtain ⟨X,π,h⟩ := limit (approximate hm hc rows hn)
  refine exact_occupation X π hc ?_ h
  intro s hs t ht
  exact Relation.ReflTransGen.mono (fun _ _ h => Edge.safe hm hc h) _ _ (connect s hs t ht)

theorem statewise (hf : G.Floor m) (cap : G.Cap m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t))
    (connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Edge G m c C) s t)
    (s : S) (hs : s ∈ C) : G.Statewise s := by
  obtain ⟨_,_,⟨O⟩⟩ := occupation (hf.converges cap) hc rows ⟨s,hs⟩ connect
  exact O.statewise cap s hs

#print axioms statewise
end UE.Game.Guardian
