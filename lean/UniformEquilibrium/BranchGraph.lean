import UniformEquilibrium.BranchShared

/-! Communication with slack. Quantifying over all positive slack at
the limiting threshold makes the weak predicate closed, so there is no
need to retain the supports of a converging sequence of profiles. -/
noncomputable section
namespace UE.Game
open Filter Set Topology Discounted Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H B : Finset S} {η c b κ : ℝ} {D : G.Data}
    {x α w : I → ℝ} {V : S → (I → ℝ) → ℝ} {m : S → I → ℝ} {L : Set (I → ℝ)}

/-- Every positive increase over the test threshold permits communication. -/
def WeakComm (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (η : ℝ) (C : Finset S) : Prop :=
  ∀ r : ℝ, 2 * η < r → G.Communicates m α r C

/-- Some lower threshold still permits communication. -/
def StrongComm (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (η : ℝ) (C : Finset S) : Prop :=
  ∃ r : ℝ, η < r ∧ r < 2 * η ∧ G.Communicates m α r C

theorem StrongComm.weak (h : G.StrongComm m α η C) : G.WeakComm m α η C := by
  obtain ⟨r,_,hr,hc⟩ := h
  exact fun q hq => hc.raise (fun i => add_le_add_right (hr.trans hq).le _)

theorem StrongComm.near (h : G.StrongComm m α η C) :
    ∀ᶠ β in 𝓝 α, G.StrongComm m β η C := by
  obtain ⟨r,hr,hr',hc⟩ := h
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  have he : ∀ᶠ β in 𝓝 α, ∀ i, α i + r ≤ β i + q := by
    refine eventually_all.mpr fun i => ?_
    have hl : α i + r < α i + q := by linarith
    exact (((continuous_apply i).add continuous_const).tendsto α).eventually (le_mem_nhds hl)
  exact he.mono (fun _ hh => ⟨q,hr.trans hq,hq',hc.raise hh⟩)

theorem weakComm_limit {T : Type*} {f : Filter T} [NeBot f] {β : T → I → ℝ}
    (ht : Tendsto β f (𝓝 α)) (h : ∀ᶠ n in f, G.WeakComm m (β n) η C) :
    G.WeakComm m α η C := by
  intro r hr
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have he : ∀ᶠ n in f, ∀ i, β n i + q ≤ α i + r := by
    refine eventually_all.mpr fun i => ?_
    have hl : α i + q < α i + r := by linarith
    exact ((tendsto_pi_nhds.mp ht i).add_const q).eventually (ge_mem_nhds hl)
  obtain ⟨n,hn,hn'⟩ := (h.and he).exists
  exact (hn q hq).raise hn'

theorem WeakComm.region (h : G.WeakComm D.m α η C)
    (P : Landscape D η c V) (hu : ∀ t ∈ C, ¬ G.Statewise t)
    (hb : ∀ t ∈ C, α ∈ D.box η t) : Region D η c V C α :=
  ⟨P,hu,hb,h _ (by linarith only [P.small.1])⟩

theorem WeakComm.region_of_common (h : G.WeakComm D.m α η C)
    (P : Landscape D η c V) (hu : ∀ t ∈ C, ¬ G.Statewise t)
    (hc : ∀ t ∈ C, L ∈ parts (below (V t) (D.lo η t) (G.high t) b))
    (hm : Minima L α) : Region D η c V C α := by
  refine h.region P hu (fun t ht => ?_)
  rw [Data.box_eq]
  exact hm.bounds ((part_subset (hc t ht)).trans inter_subset_left)

/-- A bottom class of a graph communicates for its own smaller
internal-state requirement. -/
theorem communicates_bottom (h : Top.Bottom (G.Edge m α κ C) C B) :
    G.Communicates m α κ B := by
  intro s hs t ht
  have step {v : S} (p : Relation.ReflTransGen (G.Edge m α κ C) s v) :
      v ∈ B ∧ Relation.ReflTransGen (G.Edge m α κ B) s v := by
    induction p with
    | refl => exact ⟨hs,.refl⟩
    | @tail a v _ he ih =>
      obtain ⟨ha,y,hy,hv⟩ := he
      have inside : G.Stays B y := fun z hz => h.2.2.1 a ih.1 z ⟨ha,y,hy,hz⟩
      exact ⟨inside v hv,ih.2.tail ⟨ih.1,y,⟨inside,hy.2⟩,hv⟩⟩
  exact (step (h.2.2.2 s hs t ht)).2

theorem strongComm_or_cut (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (hη : 0 < η)
    (hc : C.Nonempty) :
    G.StrongComm m α η C ∨ ∃ κ, η < κ ∧ κ < 2*η ∧
      ∃ B ⊂ C, Top.Bottom (G.Edge m α κ C) C B ∧ G.StrongComm m α η B := by
  by_cases h : G.StrongComm m α η C
  · exact .inl h
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (show η < 2*η by linarith)
  obtain ⟨B,hB⟩ := Top.bottom_exists (G.Edge m α κ C)
    (fun s t he => by obtain ⟨_,x,hx,hp⟩ := he; exact hx.1 t hp) hc
  have hs : G.StrongComm m α η B := ⟨κ,hκ,hκ',communicates_bottom hB⟩
  refine .inr ⟨κ,hκ,hκ',B,⟨hB.2.1,?_⟩,hB,hs⟩
  intro hh
  exact h ((Finset.Subset.antisymm hB.2.1 hh) ▸ hs)

theorem WeakComm.subset_bottom (h : G.WeakComm m α η C)
    (hη : 0 < η) (hα : α ≤ w) (hc : C ⊆ H)
    (hb : Top.Bottom (G.Edge m w (3*η) H) H B)
    (hs : s ∈ C) (hs' : s ∈ B) : C ⊆ B := by
  intro t ht
  have hp := h _ (show 2*η < 3*η by linarith) s hs t ht
  clear ht
  induction hp with
  | refl => exact hs'
  | @tail a v _ he ih =>
    obtain ⟨ha,x,hx,hv⟩ := he
    exact hb.2.2.1 a ih v ⟨hc ha,x,⟨fun z hz => hc (hx.1 z hz),
      fun i d => (hx.2 i d).trans (add_le_add_left (hα i) _)⟩,hv⟩

#print axioms weakComm_limit
#print axioms strongComm_or_cut
#print axioms WeakComm.subset_bottom
end UE.Game
