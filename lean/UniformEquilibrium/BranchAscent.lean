import UniformEquilibrium.BranchFloors

/-! Right-continuation on a regular interval, up to and including
the open sublevel at the terminal height. The limiting certificate
may differ from those used at the preceding regular levels. -/
noncomputable section
namespace UE.Game.Regular
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}
variable (R : Regular D η c V a b U W)


/-- A one-sided form of continuous induction. The least possible failure
would be reached from below and then passed by a short right step. -/
theorem continue_right {P : ℝ → Prop}
    (progress : ∀ r ∈ Ico a b, (∀ t ∈ Ico a r, P t) → P r ∧ ∀ᶠ t in 𝓝[>] r, P t) :
    ∀ r ∈ Ico a b, P r := by
  intro r hr
  by_contra hn
  let Y := {t ∈ Ico a b | ¬ P t}
  have hy : r ∈ Y := ⟨hr,hn⟩
  have hb : a ∈ lowerBounds Y := fun t ht => ht.1.1
  let m := sInf Y
  have hm := isGLB_csInf (show Y.Nonempty from ⟨r,hy⟩) ⟨a,hb⟩
  have h₀ : a ≤ m := hm.2 hb
  have h₁ : m < b := (hm.1 hy).trans_lt hr.2
  have h₂ : ∀ t ∈ Ico a m, P t := by
    intro t ht
    by_contra ht'
    exact ht.2.not_ge (hm.1 (show t ∈ Y from ⟨⟨ht.1,ht.2.trans h₁⟩,ht'⟩))
  obtain ⟨hp,he⟩ := progress m ⟨h₀,h₁⟩ h₂
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine (show m < v from hv).not_ge (hm.2 ?_)
  intro t ht
  have ht' : m < t := lt_of_le_of_ne (hm.1 ht) (by rintro rfl; exact ht.2 hp)
  exact le_of_not_gt (fun hl => ht.2 (hv' ⟨ht',hl⟩))

variable {Q T : ℝ → (I → ℝ) → Prop}

theorem ascent (hne : C.Nonempty) (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hi : R.Common C a α) (hf : Floors D η C α) (hQ : Q a α)
    (step : ∀ r ∈ Ico a b, ∀ β, R.Common C r β → Q r β →
      Region D η c V C β ∧ ∀ᶠ t in 𝓝[>] r, ∀ γ, R.Common C t γ → Q t γ)
    (limit : ∀ r ∈ Ioc a b, ∀ β, R.Common C r β →
      (∀ t ∈ Ico a r, ∃ γ, R.Common C t γ ∧ Q t γ) →
      (r < b → Q r β) ∧ (r = b → T r β)) :
    (∀ r ∈ Ico a b, ∃ β, R.Common C r β ∧ Q r β) ∧
      ∃ β, R.Common C b β ∧ T b β := by
  obtain ⟨s,hsc⟩ := hne
  let P (r : ℝ) := ∃ β, R.Common C r β ∧ Q r β
  have hlim (r : ℝ) (hr : a < r) (hp : ∀ t ∈ Ico a r, P t) :
      R.Common C r (R.coord s r) := by
    refine R.common_limit hs hr ?_ hsc
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    obtain ⟨γ,hγ,_⟩ := hp t ⟨ht.1.le,ht.2⟩
    exact ⟨γ,hγ⟩
  have main : ∀ r ∈ Ico a b, P r := by
    apply continue_right
    intro r hr hp
    have here : P r := by
      rcases hr.1.eq_or_lt with he | h
      · subst r
        exact ⟨α,hi,hQ⟩
      have hm := hlim r h hp
      exact ⟨_,hm,(limit r ⟨h,hr.2.le⟩ _ hm hp).1 hr.2⟩
    refine ⟨here,?_⟩
    obtain ⟨β,hm,hq⟩ := here
    obtain ⟨reg,next⟩ := step r hr β hm hq
    have h' := R.uniform_floors hs hr hi hf hm
    filter_upwards [R.common_next hr hm h' reg hsc,next] with t ht ht'
    exact ⟨_,ht,ht' _ ht⟩
  have hb := hlim b R.lt main
  exact ⟨main,_,hb,(limit b ⟨R.lt,le_rfl⟩ _ hb main).2 rfl⟩

#print axioms ascent
end UE.Game.Regular
