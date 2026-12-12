import UniformEquilibrium.NestedCredit

/-! Compactness is needed only for a finite collection of contact points.
The limiting points need not agree with an earlier selection. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}
open scoped ContDiff
namespace File


variable {T : Type*} {f : Filter T} [NeBot f] {r : T → ℝ} {β' : T → I → ℝ}
    {X : T → S → Set (I → ℝ)}

theorem Position.matching (h : P.Position D η c V b U w α C v g)
    (app : ∀ t ∈ C, Approaches (fun n => X n t) f (U t))
    (hr : Tendsto r f (𝓝 b))
    (tu : ∀ᶠ n in f, D.Tuple η V (r n) (X n))
    (pos : ∀ᶠ n in f, P.Position D η c V (r n) (X n) w (β' n) C v g)
    (cov : ∀ᶠ n in f, P.plan.Covered D.m η (β' n) C) :
    ∃ᶠ n in f, P.Credit D η V (r n) (X n) (β' n) C v ↔ P.Credit D η V b U α C v := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  have hm := pos.mono fun _ p => p.minima
  have tend := (app s₀ hs₀).minima (h.minima s₀ hs₀) (hm.mono fun _ p => p s₀ hs₀)
  choose! Y hY using fun n (ht : D.Tuple η V (r n) (X n))
    (hp : P.Position D η c V (r n) (X n) w (β' n) C v g)
    (hc : P.plan.Covered D.m η (β' n) C) =>
      sites_exists h.reg.land ht h.ne h.reg.unsolved hp.minima hp.common hc h.ready.sup
  have he : ∀ᶠ n in f, Sites D η V (r n) (X n) (β' n) C P.plan (Y n) := by
    filter_upwards [tu,pos,cov] with n ht hp hc
    exact hY n ht hp hc
  obtain ⟨l,hl,ne,z,tz,hz⟩ := sites_limit h.reg.land h.ne h.reg.unsolved h.minima h.common
    h.ready.sup app hr tu hm (pos.mono fun _ p => p.common) he cov
  have ht := (tend.mono_left hl).prodMk_nhds tz
  have near : ∀ᶠ n in l, ∀ s ∈ C, ∀ t ∈ C, (P.shift (V s) (β' n,Y n)).Carries G C t (v t) ↔
      (P.shift (V s) (α,z)).Carries G C t (v t) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      eventually_all.mpr fun t => eventually_all.mpr fun htc => ?_
    filter_upwards [ht.eventually (h.local_index hs hz htc),pos.filter_mono hl,he.filter_mono hl]
      with n heq hp hy
    exact heq _ _ hp hy _
  refine Frequently.filter_mono (f := l) (Eventually.frequently ?_) hl
  filter_upwards [pos.filter_mono hl,he.filter_mono hl,near] with n hp hy hnear
  exact ⟨fun hc => ⟨z,hz,fun s hs t ht => (hnear s hs t ht).mp (hp.any_site hc hy s hs t ht)⟩,
    fun hc => ⟨Y n,hy,fun s hs t ht => (hnear s hs t ht).mpr (h.any_site hc hz s hs t ht)⟩⟩

structure Travel (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (w α : I → ℝ) (C : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop extends P.Position D η c V b U w α C v g where
  full : P.plan.Covered D.m η α C
  credit : P.Credit D η V b U α C v

theorem Travel.real (h : P.Travel D η c V b U w α C v g) :
    ∃ Q : File I S, Q.Present D η V b U α C v g ∧ Q.plan.Covered D.m η α C := by
  obtain ⟨Q,hQ,eq⟩ := h.toPosition.realize h.credit
  exact ⟨Q,hQ,by unfold Scheme.Covered; rw [eq]; exact h.full⟩

#print axioms Position.matching
end File
end UE.Game.Nested
