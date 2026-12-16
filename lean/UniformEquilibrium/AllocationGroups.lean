import UniformEquilibrium.AllocationPieces

/-! Local index contributions from a finite family of disjoint strict rectangles. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {Q : Set (S → I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}

/-- All best responses on the rectangle are internal. -/
def confines (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (u : S → I → ℝ) : Prop :=
  ∀ x ∈ rectangle M, ∀ i d, (∀ b, G.ordinary s u x i b ≤ G.ordinary s u x i d) → d ∈ M i

/-- The equilibrium group attached to this rectangle. -/
def group (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (u : S → I → ℝ) :=
  eqSet (G.ordinary s u) ∩ rectangle M

/-- Union of a finite collection of equilibrium groups. -/
def groups (G : Game A) (s : S) (J : Finset (∀ i, Finset (A s i))) (u : S → I → ℝ) :
    Set (Mix A s) := {x | ∃ M ∈ J, x ∈ G.group s M u}

omit [∀ s i, Nonempty (A s i)] in
theorem confines.eventually (h : G.confines s M u) :
    ∀ᶠ v in 𝓝 u, G.confines s M v := by
  let bad (i : I) (d : A s i) : Set ((S → I → ℝ) × Mix A s) :=
    ⋂ b, {q | G.ordinary s q.1 q.2 i b ≤ G.ordinary s q.1 q.2 i d}
  have closed (i : I) (d : A s i) : IsClosed (bad i d) := by
    have hc := (continuous_apply i).comp (G.continuous_ordinary s)
    exact isClosed_iInter fun b => isClosed_le ((continuous_apply b).comp hc)
      ((continuous_apply d).comp hc)
  let T := ⋃ i, ⋃ d ∉ M i, bad i d
  have ht : IsClosed T := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun _ => closed i d
  have he : ∀ᶠ v in 𝓝 u, ∀ x ∈ rectangle M, (v,x) ∉ T := by
    refine (rectangle_closed M).isCompact.eventually_forall_of_forall_eventually
      (P := fun v x => (v,x) ∉ T) ?_
    intro x hx
    refine ht.isOpen_compl.mem_nhds ?_
    simp only [Set.mem_compl_iff,T,bad,Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq]
    exact fun ⟨i,d,hn,hd⟩ => hn (h _ hx i d hd)
  filter_upwards [he] with v hv x hx i d hd
  by_contra hn
  apply hv x hx
  simp only [T,bad,Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨i,d,hn,hd⟩

theorem piece_group (h : ∀ v ∈ Q, G.confines s M v) : G.Piece s Q (G.group s M) where
  sub _ _ _ hx := hx.1
  closed := by
    intro P _ w hw _
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    exact ((G.isClosed_ordinary s).preimage hc).inter ((rectangle_closed M).preimage continuous_snd)
  other := by
    intro P _ w hw hm
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have hg := (G.continuous_ordinary s).comp hc
    simp only [Function.comp_def] at hg
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (G.group s M) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ rectangle M} := by
      ext q
      exact ⟨fun hx => ⟨hx.1,fun hy => hx.2 ⟨hx.1,hy⟩⟩,fun hx => ⟨hx.1,fun hy => hx.2 hy.2⟩⟩
    rw [eq]
    exact rectangle_complement (F := fun p => G.ordinary s (w p)) hg (fun p => h _ (hm p))

omit [∀ s i, Nonempty (A s i)] in
theorem groups_empty (G : Game A) (s : S) : G.groups s ∅ = fun _ => ∅ := by
  ext u x
  simp [groups]

omit [∀ s i, Nonempty (A s i)] in
theorem groups_insert (G : Game A) (M : ∀ i, Finset (A s i)) (J : Finset (∀ i, Finset (A s i))) :
    G.groups s (insert M J) = fun v => G.group s M v ∪ G.groups s J v := by
  ext u x
  simp [groups]

theorem piece_groups (h : ∀ v ∈ Q, ∀ M ∈ J, G.confines s M v) :
    G.Piece s Q (G.groups s J) := by
  induction J using Finset.induction_on with
  | empty => rw [groups_empty]; exact Piece.empty _ _ _
  | @insert M J _ ih =>
    rw [groups_insert]
    exact (piece_group (fun _ hv => h _ hv _ (Finset.mem_insert_self M J))).union
      (ih fun _ hv _ hm => h _ hv _ (Finset.mem_insert_of_mem hm))

theorem groups_index (h : ∀ M ∈ J, G.confines s M u)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (hi : ∀ M ∈ J, ind (G.ordinary s u) (G.group s M u) = 1) :
    ind (G.ordinary s u) (G.groups s J u) = (J.card : ℝ) := by
  induction J using Finset.induction_on with
  | empty => rw [groups_empty,ind_empty (G.ordinary_continuous s u)]; simp
  | @insert M J hm ih =>
    have hM := Finset.mem_insert_self M J
    have hJ : J ⊆ insert M J := Finset.subset_insert M J
    have hc : ∀ v ∈ ({u} : Set _), ∀ N ∈ insert M J, G.confines s N v := by
      rintro v rfl
      exact h
    have hs : u ∈ ({u} : Set _) := rfl
    have h₁ := (piece_group (fun _ hv => hc _ hv _ hM)).isolated hs
    have h₂ := (piece_groups (J := J) (fun _ hv _ hh => hc _ hv _ (hJ hh))).isolated hs
    have dis : Disjoint (G.group s M u) (G.groups s J u) := by
      refine Set.disjoint_left.mpr ?_
      rintro x hx ⟨N,hN,hn⟩
      exact Set.disjoint_left.mp (hd M hM N (hJ hN) (fun he => hm (he.symm ▸ hN))) hx.2 hn.2
    rw [groups_insert,ind_union (G.ordinary_continuous s u) h₁ h₂ dis,hi M hM,
      ih (fun _ hn => h _ (hJ hn)) (fun _ hn _ ho => hd _ (hJ hn) _ (hJ ho))
        (fun _ hn => hi _ (hJ hn)),Finset.card_insert_of_notMem hm,Nat.cast_succ,add_comm]

#print axioms groups_index
end UE.Game
