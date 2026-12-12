import UniformEquilibrium.BranchAscent

/-! A continuation may have to replace its history and pass to a smaller
member set. Strict contraction bounds the number of such restarts, including
multiple contractions at a single level. -/
noncomputable section
namespace UE.Game.Regular
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}
variable (R : Regular D η c V a b U W)


theorem uniform_floors_from (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hq : a ≤ q) (hr : r ∈ Ico q b)
    (hm : R.Common C q α) (hf : Floors D η C α) (hn : R.Common C r β) :
    Floors D η C β := by
  rcases hr.1.eq_or_lt with he | h
  · subst r
    intro s hsc
    rw [← (hm s hsc).1.unique (hn s hsc).1]
    exact hf s hsc
  have he (s : S) (hsc : s ∈ C) (i : I) : α i = D.lo η s i ↔ β i = D.lo η s i :=
    R.land.generic.minima_floor_iff R.land.potential.smooth h
      (fun t ht => R.gap t ⟨hq.trans ht.1,ht.2.trans_lt hr.2⟩)
      ((R.tuple hq s).2 (hs s hsc)) ((R.tuple (hq.trans h.le) s).2 (hs s hsc))
      (R.mono hq h.le s) (hm s hsc).1 (hn s hsc).1 i
  exact fun s hsc i hi t htc =>
    (he t htc i).mp (hf s hsc i ((he s hsc i).mpr hi) t htc)

variable {H : Type*} {Q : H → Finset S → ℝ → (I → ℝ) → Prop}
    {T : H → Finset S → (I → ℝ) → Prop}

/-- At a level with an incoming history, either continue with that history
on the same members, or replace it at this level by one on fewer states. -/
def Progress (Q : H → Finset S → ℝ → (I → ℝ) → Prop)
    (h : H) (K : Finset S) (r : ℝ) (α : I → ℝ) : Prop :=
  (Region D η c V K α ∧ ∀ᶠ t in 𝓝[>] r, ∀ β, R.Common K t β → Q h K t β) ∨
    ∃ L ⊂ K, L.Nonempty ∧ ∃ h', Q h' L r α

/-- Weak communication is needed only at the limiting level. A strict
subgraph may cause a contraction at that very level in the next step. -/
theorem ascent_with_cuts
    (hne : C.Nonempty) (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hi : R.Common C a α) (hf : Floors D η C α) {h₀ : H} (hQ : Q h₀ C a α)
    (step : ∀ K ⊆ C, K.Nonempty → ∀ r ∈ Ico a b, ∀ h β,
      R.Common K r β → Floors D η K β → Q h K r β → R.Progress Q h K r β)
    (limit : ∀ K ⊆ C, K.Nonempty → ∀ q ∈ Ico a b, ∀ r ∈ Ioc q b, ∀ h β,
      R.Common K r β → (∀ t ∈ Ico q r, ∃ γ, R.Common K t γ ∧ Q h K t γ) →
      (r < b → Q h K r β) ∧ (r = b → T h K β)) :
    ∃ K ⊆ C, K.Nonempty ∧ ∃ h β, R.Common K b β ∧ T h K β := by
  by_contra hno
  suffices ∀ n : ℕ, ∀ K ⊆ C, K.card ≤ n → K.Nonempty → ∀ q ∈ Ico a b, ∀ h β,
      R.Common K q β → Floors D η K β → Q h K q β → False from
    this C.card C Finset.Subset.rfl le_rfl hne a ⟨le_rfl,R.lt⟩ h₀ α hi hf hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hk he q hq h β hm hfloor hstart
    obtain ⟨s,hsc⟩ := he
    have hu : ∀ s ∈ K, ¬ G.Statewise s := fun s hs' => hs s (hK hs')
    let P (r : ℝ) := ∃ γ, R.Common K r γ ∧ Q h K r γ
    have hlim (r : ℝ) (hr : q < r) (hp : ∀ t ∈ Ico q r, P t) :
        R.Common K r (R.coord s r) := by
      refine R.common_limit hu (hq.1.trans_lt hr) ?_ hsc
      filter_upwards [Ioo_mem_nhdsLT hr] with t ht
      obtain ⟨γ,hγ,_⟩ := hp t ⟨ht.1.le,ht.2⟩
      exact ⟨γ,hγ⟩
    have main : ∀ r ∈ Ico q b, P r := by
      apply continue_right
      intro r hr hp
      have here : P r := by
        rcases hr.1.eq_or_lt with heq | hlt
        · subst r
          exact ⟨β,hm,hstart⟩
        have hmem := hlim r hlt hp
        exact ⟨_,hmem,(limit K hK ⟨s,hsc⟩ q hq r ⟨hlt,hr.2.le⟩ h _ hmem hp).1 hr.2⟩
      refine ⟨here,?_⟩
      obtain ⟨γ,hγ,hq'⟩ := here
      have ff := R.uniform_floors_from hu hq.1 hr hm hfloor hγ
      have hra : r ∈ Ico a b := ⟨hq.1.trans hr.1,hr.2⟩
      rcases step K hK ⟨s,hsc⟩ r hra h γ hγ ff hq' with
        ⟨reg,next⟩ | ⟨L,hL,hne',h',hQ'⟩
      · filter_upwards [R.common_next hra hγ ff reg hsc,next] with t ht ht'
        exact ⟨_,ht,ht' _ ht⟩
      have sub : L ⊆ C := hL.1.trans hK
      have hsm := (Finset.card_lt_card hL).trans_le hk
      have hc : R.Common L r γ := fun t ht =>
        ⟨(hγ t (hL.1 ht)).1,fun v hv => (hγ t (hL.1 ht)).2 v (hL.1 hv)⟩
      have hf' : Floors D η L γ := fun t ht i hti v hv =>
        ff t (hL.1 ht) i hti v (hL.1 hv)
      exact (ih L.card hsm L sub le_rfl hne' r hra h' γ hc hf' hQ').elim
    have hb := hlim b hq.2 main
    exact hno ⟨K,hK,⟨s,hsc⟩,h,_,hb,
      (limit K hK ⟨s,hsc⟩ q hq b ⟨hq.2,le_rfl⟩ h _ hb main).2 rfl⟩

#print axioms ascent_with_cuts
end UE.Game.Regular
