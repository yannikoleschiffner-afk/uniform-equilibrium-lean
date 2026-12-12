import UniformEquilibrium.OccupationCycle

/-! A safe template may allow transitions at zero-probability actions.
To realize a communicating menu, perturb toward one pure witness for
each arc, preserving the support rectangle. -/
noncomputable section
namespace UE.Game.Occupation
open Finset Filter Topology UE.Discounted
open scoped Classical
variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ} {C : Finset S}

def Good (G : Game A) (m : S → I → ℝ) (C : Finset S) (ρ : ℝ)
    (s : S) (x : Mix A s) : Prop :=
  (∀ i d, (play i x d).mean (fun a => (G.move s a).mean (fun t => m t i)) ≤ m s i + ρ) ∧
  ∀ t, 0 < (transition G x).mass t → t ∈ C

/-- The smallest rectangle containing both the support of x and a given
witness action suffices for testing the arc. -/
def SafeEdge (G : Game A) (m : S → I → ℝ) (C : Finset S) (s t : S) : Prop :=
  s ∈ C ∧ t ∈ C ∧ ∃ (x : Mix A s) (a : Joint A s),
    Good G m C 0 s x ∧ 0 < (G.move s a).mass t ∧
    ∀ z : Joint A s, (∀ i, 0 < (x i).mass (z i) ∨ z i = a i) →
      ∀ u, 0 < (G.move s z).mass u → u ∈ C

structure SafeOccupation (G : Game A) (m : S → I → ℝ) (b : I → ℝ)
    (C : Finset S) (D : Type) [Fintype D] where
  x : ∀ s, D → Mix A s
  μ : Law (S × D)
  support : ∀ p, 0 < μ.mass p → p.1 ∈ C ∧ Good G m C 0 p.1 (x p.1 p.2)
  invariant : ∀ f : S → ℝ, μ.mean (fun p => (transition G (x p.1 p.2)).mean f) =
    μ.mean (fun p => f p.1)
  reward : ∀ i, μ.mean (fun p => (joint (x p.1 p.2)).mean
    (fun a => G.reward p.1 a i)) = b i
  floor : ∀ s ∈ C, ∀ i, m s i ≤ b i
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SafeEdge G m C) s t

section
variable {T : Type} [Fintype T]

def blend (p : Law T) (a : T) (n : ℕ) : Law T where
  mass t := ((n : ℝ) / (n+1)) * p.mass t + (1 / (n+1 : ℝ)) * (Discounted.pure a).mass t
  pos t := add_nonneg (mul_nonneg (by positivity) (p.pos t))
    (mul_nonneg (by positivity) ((Discounted.pure a).pos t))
  total := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.total, Law.total]
    field_simp

theorem blend_pos (p : Law T) (a : T) (n : ℕ) : 0 < (blend p a n).mass a := by
  simp only [blend,Discounted.pure, ↓reduceIte,mul_one]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (p.pos a)) (by positivity)

theorem blend_support (p : Law T) (a z : T) (n : ℕ) (h : 0 < (blend p a n).mass z) :
    0 < p.mass z ∨ z = a := by
  by_contra! h'
  have eq := le_antisymm h'.1 (p.pos _)
  simp [blend,Discounted.pure,h'.2,eq] at h

theorem blend_limit (p : Law T) (a : T) : Tendsto (blend p a) atTop (𝓝 p) := by
  have ind : IsInducing (Law.mass (T := T)) := ⟨rfl⟩
  apply ind.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun t => ?_
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : Tendsto (fun n : ℕ => (n : ℝ)/(n+1)) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => by dsimp; field_simp; ring)
  simpa only [one_mul,zero_mul,add_zero,Function.comp_apply,blend] using
    (hn.mul_const (p.mass t)).add (h.mul_const ((Discounted.pure a).mass t))

theorem positive_entry (p : Law T) : ∃ t, 0 < p.mass t := by
  by_contra! h
  have h' := sum_nonpos (s := univ) (fun t _ => h t)
  rw [p.total] at h'
  norm_num at h'
end

theorem SafeEdge.route {s t : S} (e : SafeEdge G m C s t) (hρ : 0 < ρ) :
    ∃ y : Mix A s, Good G m C ρ s y ∧ 0 < (transition G y).mass t := by
  obtain ⟨_,_,x,a,hx,ha,hr⟩ := e
  let y (n : ℕ) : Mix A s := fun i => blend (x i) (a i) n
  have lim : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.mpr fun _ => blend_limit _ _
  have near : ∀ᶠ n : ℕ in atTop, ∀ i d, (play i (y n) d).mean
      (fun z => (G.move s z).mean (fun u => m u i)) ≤ m s i + ρ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    let f := fun z => (G.move s z).mean (fun u => m u i)
    have h := ((continuous_play_mean i f d).tendsto x).comp lim
    exact h.eventually (ge_mem_nhds (show (play i x d).mean f < m s i + ρ by
      exact (hx.1 i d).trans_lt (add_lt_add_right hρ _)))
  obtain ⟨n,hn⟩ := near.exists
  have hp : 0 < (joint (y n)).mass a :=
    prod_pos fun i _ => blend_pos (x i) (a i) n
  refine ⟨y n, ⟨hn, ?_⟩,transition_pos a hp t ha⟩
  intro u hu
  by_contra notin
  have hz : (joint (y n)).mean (fun z => (G.move s z).mass u) ≤
      (joint (y n)).mean (fun _ => 0) := by
    refine Law.mono_support _ fun z hz => le_of_not_gt fun h =>
      notin (hr z (fun i => blend_support _ _ _ n (action_of_pos hz i)) u h)
  rw [Law.const] at hz
  exact hu.not_ge hz


theorem outgoing {s t : S} (p : Relation.ReflTransGen (SafeEdge G m C) s t) :
    s = t ∨ ∃ u, SafeEdge G m C s u := by
  induction p with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rcases ih with rfl | h
    · exact Or.inr ⟨_,e⟩
    exact Or.inr h

def extend (p : Law (S × D)) : Law (S × (D ⊕ S)) where
  mass q := match q.2 with
    | .inl d => p.mass (q.1,d)
    | .inr _ => 0
  pos := by
    rintro ⟨s,d|t⟩
    · exact p.pos (s,d)
    exact le_rfl
  total := by
    rw [Fintype.sum_prod_type, ← p.total, Fintype.sum_prod_type]
    simp [Fintype.sum_sum_type]

theorem extend_mean (p : Law (S × D)) (f : S × (D ⊕ S) → ℝ) :
    (extend p).mean f = p.mean (fun q => f (q.1,.inl q.2)) := by
  simp [Law.mean,extend,Fintype.sum_prod_type,Fintype.sum_sum_type]

namespace SafeOccupation
variable (O : SafeOccupation G m b C D)

include O in
theorem available (s : S) (hs : s ∈ C) : ∃ x : Mix A s, Good G m C 0 s x := by
  obtain ⟨⟨t,d⟩,hp⟩ := positive_entry O.μ
  have ht := O.support (t,d) hp
  rcases outgoing (O.connect s hs t ht.1) with rfl | ⟨u,_,_,x,_,hx,_⟩
  · exact ⟨_,ht.2⟩
  exact ⟨x,hx⟩

theorem weaken {s : S} {x : Mix A s} (h : Good G m C 0 s x) (hρ : 0 < ρ) :
    Good G m C ρ s x :=
  ⟨fun i d => (h.1 i d).trans (add_le_add_right hρ.le _),h.2⟩

include O in
theorem menu (hρ : 0 < ρ) : ∃ M : Menu G m b ρ (D ⊕ S), M.C = C := by
  obtain ⟨⟨s₀,d₀⟩,_⟩ := positive_entry O.μ
  have filler (s : S) : ∃ y : Mix A s, s ∈ C → Good G m C ρ s y := by
    by_cases hs : s ∈ C
    · obtain ⟨x,hx⟩ := O.available s hs
      exact ⟨x,fun _ => weaken hx hρ⟩
    exact ⟨O.x s d₀,fun h => (hs h).elim⟩
  choose base hb using filler
  have route (s t : S) : ∃ y : Mix A s, (s ∈ C → Good G m C ρ s y) ∧
      (SafeEdge G m C s t → 0 < (transition G y).mass t) := by
    by_cases he : SafeEdge G m C s t
    · obtain ⟨y,hy,ht⟩ := he.route hρ
      exact ⟨y,fun _ => hy,fun _ => ht⟩
    exact ⟨base s,hb s,fun h => (he h).elim⟩
  choose via hv hp using route
  let x (s : S) : D ⊕ S → Mix A s
    | .inl d => if 0 < O.μ.mass (s,d) then O.x s d else base s
    | .inr t => via s t
  have good (s : S) (hs : s ∈ C) (k : D ⊕ S) : Good G m C ρ s (x s k) := by
    cases k with
    | inr t => exact hv s t hs
    | inl d =>
      dsimp only [x]
      split
      · next h => exact weaken (O.support (s,d) h).2 hρ
      exact hb s hs
  have same (q : S × D) (hq : 0 < O.μ.mass q) : x q.1 (.inl q.2) = O.x q.1 q.2 := by
    simp [x,hq]
  refine ⟨{
    C := C
    x := x
    floor := O.floor
    safe := fun s hs k i d =>
      ((good s hs k).1 i d).trans (add_le_add_left (O.floor s hs i) _)
    closed := fun s hs k => (good s hs k).2
    connect := by
      intro s hs t ht
      refine Relation.ReflTransGen.mono ?_ s t (O.connect s hs t ht)
      intro u v he
      exact ⟨he.1,he.2.1,Sum.inr v,hp u v he⟩
    μ := extend O.μ
    support := by
      rintro ⟨s,d|t⟩ h
      · exact (O.support (s,d) h).1
      exact (lt_irrefl (0 : ℝ) h).elim
    invariant := by
      intro f
      rw [extend_mean,extend_mean,← O.invariant f]
      exact O.μ.congr_support fun q hq => by rw [same q hq]
    reward := by
      intro i
      rw [extend_mean,← O.reward i]
      exact O.μ.congr_support fun q hq => by rw [same q hq]
  },rfl⟩

include O in
theorem statewise (hcap : G.Cap m) (s : S) (hs : s ∈ C) : G.Statewise s := by
  let _ : Nonempty S := ⟨s⟩
  refine menu_statewise G m b s hcap ?_
  intro ρ hp
  obtain ⟨M,eq⟩ := O.menu hp
  exact ⟨D ⊕ S,inferInstance,inferInstance,M,eq.symm ▸ hs⟩

include O in
theorem anchor (hcap : G.Cap m) (s : S) (hs : s ∈ C) (e : ℝ) (he : 0 < e) :
    G.Anchor s b e := by
  let _ : Nonempty S := ⟨s⟩
  have hp : 0 < e / 4 := by positivity
  obtain ⟨M,eq⟩ := O.menu hp
  obtain ⟨P,hP⟩ := M.cycle hp
  obtain ⟨q,hq⟩ := hP s (eq.symm ▸ hs)
  exact P.anchor hp M.bound q s hq hcap (by linarith)

include O in
theorem implementation (hcap : G.Cap m) (ε : ℝ) (hε : 0 < ε) :
    ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ ≤ 1 ∧
      ∀ s ∈ C, (∀ n ≥ N, G.Pass s σ b ε (fun u => avg u n)) ∧
        ∀ q : ℝ, 0 < q → q ≤ q₀ → G.Pass s σ b ε (fun u => disc u q) := by
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  have eq : ε = 4 * e := by dsimp [e]; ring
  obtain ⟨⟨s₀,d₀⟩,_⟩ := positive_entry O.μ
  have bb (i : I) : |b i| ≤ G.B := by
    rw [← O.reward i]
    exact Law.bound _ fun p => Law.bound _ fun a => G.bounded _ a i
  have plans (s : S) : ∃ (σ : Profile A) (N : ℕ), s ∈ C → ∀ n ≥ N, ∀ i,
      b i ≤ avg (G.stream s σ i) n + e ∧
      ∀ τ, Deviation σ τ i → avg (G.stream s τ i) n ≤ b i + e := by
    by_cases hs : s ∈ C
    · obtain ⟨σ,N,_,h⟩ := O.anchor hcap s hs e he
      exact ⟨σ,N,fun _ => h⟩
    exact ⟨fun i _ t => O.x t d₀ i,1,fun h => (hs h).elim⟩
  choose σ cutoff ready using plans
  let N := max 1 (univ.sup cutoff)
  have hn : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm (s : S) : cutoff s ≤ N :=
    (le_sup (f := cutoff) (mem_univ s)).trans (le_max_right _ _)
  obtain ⟨q₀,hq,hq',hd⟩ := abel G.nonneg N he
  refine ⟨glue σ,N,q₀,hn,hq,hq',?_⟩
  intro s hs
  have works := ready s hs
  constructor
  · intro n h
    apply G.pass_glue
    intro i
    obtain ⟨lo,hi⟩ := works n ((hm s).trans h) i
    have self := hi (σ s) (fun _ _ => rfl)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,fun τ ht => by linarith [hi τ ht]⟩
  intro q hq0 hq1
  apply G.pass_glue
  intro i
  have c := disc_const (b i) hq0 (hq1.trans hq')
  have lo := hd (fun _ => b i) _ (fun _ => bb i) (G.stream_bound s (σ s) i)
    (fun n h => by
      rw [avg_constant _ (hn.trans_le h)]
      exact (works n ((hm s).trans h) i).1) q hq0 hq1
  rw [c] at lo
  have hi (τ : Profile A) (ht : Deviation (σ s) τ i) :
      disc (G.stream s τ i) q ≤ b i + 2 * e := by
    rw [← c]
    exact hd _ _ (G.stream_bound s τ i) (fun _ => bb i)
      (fun n h => by
        rw [avg_constant _ (hn.trans_le h)]
        exact (works n ((hm s).trans h) i).2 τ ht) q hq0 hq1
  have self := hi (σ s) (fun _ _ => rfl)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun τ ht => by linarith [hi τ ht]⟩

#print axioms implementation
#print axioms SafeEdge.route
#print axioms menu
#print axioms statewise
end SafeOccupation
end UE.Game.Occupation
