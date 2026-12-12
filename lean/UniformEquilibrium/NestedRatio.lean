import UniformEquilibrium.NestedBasic

/-! A contraction to a bottom class preserves a definite fraction
of the escape probability under every minimal change of actions. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {κ : ℝ}

theorem stay_rectangle (hB : Bottom (G.Edge m w κ C) C B) (hη : η < κ)
    (hs : s ∈ B) (hx : G.Admits m w η C x) :
    ExitRatio.Rectangle (Esc G B s) (Esc G C s) (raw x) := by
  intro z hz
  obtain ⟨t,ht,hn⟩ := (esc_pos _ _).mp hz
  by_contra! h
  have stay (n : ℕ) : G.Stays C (tremble x z univ n) := by
    apply hazard_closed
    rw [hazard,transition_mean]
    refine (Law.mono_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0).le
    intro d hd
    by_contra! hp
    obtain ⟨i,hi,hl⟩ := h d hp
    exact (tremble_support _ _ _ _ i _ (action_of_pos hd i)).elim
      (fun p => p.not_ge hl) (fun u => hi u.2)
  have lim : ∀ᶠ n in atTop, ∀ i d, G.ordinary s m (tremble x z univ n) i d ≤ w i + κ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have hlim := ((continuous_play_mean i
      (fun a : Joint A s => (G.move s a).mean (fun v => m v i)) d).tendsto x).comp
      (tremble_limit x z univ)
    exact hlim.eventually (ge_mem_nhds ((hx.2 i d).trans_lt (by linarith)))
  obtain ⟨n,hbound⟩ := lim.exists
  have hp : 0 < (joint (tremble x z univ n)).mass z := by
    refine prod_pos fun i _ => ?_
    simpa only [tremble,mem_univ,↓reduceIte] using blend_pos (x i) (z i) n
  exact hn (hB.2.2.1 s hs t ⟨hB.2.1 hs,_,⟨stay n,hbound⟩,reachable hp ht⟩)

/-- The class in the admissibility condition is the parent. Thus the
bound also applies at a simultaneous birth, including unprocessed states. -/
theorem bottom_ratio (hB : Bottom (G.Edge m w κ C) C B) (hη : η < κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ B, ∀ x : Mix A s, G.Admits m w η C x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays B (force x a K)) →
      hazard G B (force x a J) ≤ k * hazard G C (force x a J) := by
  have per (s : S) : ∃ k : ℝ, 0 ≤ k ∧
      (s ∈ B → ∀ x : Mix A s, G.Admits m w η C x →
        ∀ᶠ y in 𝓝 x, hazard G B y ≤ k * hazard G C y) := by
    by_cases hs : s ∈ B
    · have h := (compact_admits (G := G) (w := w) (η := η) (C := C) m s).image raw_cont
      obtain ⟨k,hk,h'⟩ := ExitRatio.uniform_ratio (f := Esc G B s) (g := Esc G C s)
        h (esc_nonneg s) (by
          rintro _ ⟨x,hx,rfl⟩
          exact stay_rectangle hB hη hs hx)
      refine ⟨k,hk,?_⟩
      intro _ x hx
      filter_upwards [(raw_cont.tendsto x).eventually (h' (raw x) ⟨x,hx,rfl⟩)] with y hy
      rw [hazard_prob,hazard_prob]
      exact hy (raw_box y)
    exact ⟨0,le_rfl,fun h => (hs h).elim⟩
  choose k hk ok using per
  have sk := sum_nonneg (s := univ) (fun s _ => hk s)
  refine ⟨(∑ s, k s) + 1,by positivity,?_⟩
  intro s hs x hx a J stay
  obtain ⟨n,hn⟩ := ((tremble_limit x a J).eventually (ok s hs x hx)).exists
  have st : ∀ K, K ⊂ J → G.Stays C (force x a K) :=
    fun K hK => (stay K hK).mono hB.2.1
  rw [hazard_scale stay n, hazard_scale st n] at hn
  exact (ExitRatio.cancel_rare (by positivity) hn).trans
    (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := k) (fun t _ => hk t) (mem_univ s)).trans
      (le_add_of_nonneg_right zero_le_one)) (hazard_nonneg _))

#print axioms bottom_ratio
end UE.Game.Nested
