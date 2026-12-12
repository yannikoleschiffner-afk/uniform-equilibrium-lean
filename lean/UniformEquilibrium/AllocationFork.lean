import UniformEquilibrium.AllocationSwitch
import UniformEquilibrium.Rectangles

/-! At the start of an event, each unresolved upper component is either
the closure of one incoming component or contains the common critical label.
A block of pending states is either all births or all binary switches. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

namespace Data

def Single (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (s : S) (L : Set (I → ℝ)) : Prop :=
  ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), L = closure C

structure Fork (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (s : S) (w : I → ℝ) (L : Set (I → ℝ)) : Prop where
  peak : w ∈ peaks (V s) (D.lo η s) (G.high s) a
  shape : L = {w} ∨ ∃ C T, C ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
    T ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧ C ≠ T ∧
    L = closure C ∪ closure T ∧ w ∈ closure C ∧ w ∈ closure T

theorem Fork.mem (h : D.Fork η V a s w L) : w ∈ L := by
  rcases h.shape with he | ⟨C,T,_,_,_,he,hw,_⟩
  · rw [he]; exact rfl
  rw [he]; exact Or.inl hw

theorem Fork.approach (h : D.Fork η V a s w L)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) (hcl : closure C ⊆ L) :
    w ∈ closure C := by
  obtain ⟨x,hx⟩ := part_nonempty hc
  have hh := hcl (subset_closure hx)
  rcases h.shape with he | ⟨A,T,ha,ht,_,he,hwa,hwt⟩
  · have eq : x = w := Set.mem_singleton_iff.mp (he ▸ hh)
    exact eq ▸ subset_closure hx
  rw [he] at hh
  rcases hh with hh | hh
  · rwa [part_eq_of_meet hc ha hx (part_mem_of_closure ha (part_subset hc hx) hh)]
  rwa [part_eq_of_meet hc ht hx (part_mem_of_closure ht (part_subset hc hx) hh)]

theorem Fork.branches (h : D.Fork η V a s w L)
    (p : Poles (V s) (D.lo η s) (G.high s) a w e C T) (hl : L ≠ {w}) :
    C ≠ T ∧ L = closure C ∪ closure T := by
  obtain ⟨A,Y,ha,hy,ne,he,hwa,hwy⟩ := h.shape.resolve_left hl
  refine ⟨p.distinct ha hy hwa hwy ne,?_⟩
  rcases p.cover A ha hwa with rfl | rfl <;> rcases p.cover Y hy hwy with h' | h'
  · exact (ne h'.symm).elim
  · rwa [h'] at he
  · rw [he,h',Set.union_comm]
  exact (ne h'.symm).elim

theorem Upper.fork (h : D.Upper η V a U) (l : G.Landscape D η c V) (hs : ¬ G.Statewise s)
    (hn : ¬ D.Single η V a s (U s)) : ∃ w, D.Fork η V a s w (U s) := by
  cases l.generic.classify l.potential.smooth ((h s).2 hs) with
  | birth x hp he => exact ⟨x,hp,Or.inl he⟩
  | single C hc he => exact (hn ⟨C,hc,he⟩).elim
  | merger x d C T hp _ _ hc ht ne he hi =>
    have hx : x ∈ closure C ∩ closure T := hi.symm ▸ (Set.mem_singleton x)
    exact ⟨x,hp,Or.inr ⟨_,_,hc,ht,ne,he,hx⟩⟩

theorem Upper.pending (h : D.Upper η V a U) (l : G.Landscape D η c V) :
    ∃ (H : Finset S) (w : I → ℝ), (∀ s ∈ H, ¬ G.Statewise s ∧ D.Fork η V a s w (U s)) ∧
      ∀ s ∉ H, ¬ G.Statewise s → D.Single η V a s (U s) := by
  let H := Finset.univ.filter fun s => ¬ G.Statewise s ∧ ¬ D.Single η V a s (U s)
  have ex (s) (hs : s ∈ H) : ∃ w, D.Fork η V a s w (U s) :=
    h.fork l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  have single (s) (hs : s ∉ H) (hu : ¬ G.Statewise s) : D.Single η V a s (U s) :=
    by_contra fun hn => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hn⟩)
  by_cases hn : H.Nonempty
  · obtain ⟨s,hs⟩ := hn
    obtain ⟨w,hw⟩ := ex s hs
    refine ⟨H,w,fun t ht => ⟨(Finset.mem_filter.mp ht).2.1,?_⟩,single⟩
    obtain ⟨v,hv⟩ := ex t ht
    exact (l.generic.peak_eq hv.peak hw.peak) ▸ hv
  exact ⟨H,0,fun _ hs => (hn ⟨_,hs⟩).elim,single⟩
end Data

namespace Block

theorem forks (B : Block D η c V H R a w u) (h : D.Upper η V a U)
    (hf : ∀ t ∈ R, D.Fork η V a t w (U t)) :
    (∀ t ∈ R, U t = {w}) ∨ ∃ (e : I → ℝ) (P N : S → Set (I → ℝ)),
      ∀ t ∈ R, Down D η V t w e ∧
        Poles (V t) (D.lo η t) (G.high t) a w e (P t) (N t) ∧
        P t ≠ N t ∧ U t = closure (P t) ∪ closure (N t) := by
  by_cases hh : ∀ t ∈ R, U t = {w}
  · exact Or.inl hh
  push Not at hh
  obtain ⟨s,hs,hn⟩ := hh
  obtain ⟨C,T,hc,_,_,_,hw,_⟩ := (hf s hs).shape.resolve_left hn
  obtain ⟨e,he⟩ := B.down_of_incoming hs hc hw
  obtain ⟨P,N,hp⟩ := B.branches hs he
  refine Or.inr ⟨e,P,N,fun t ht => ⟨B.down_of_down hs ht he,hp t ht,
    (hf t ht).branches (hp t ht) ?_⟩⟩
  intro eq
  have hm := (hp t ht).plus
  have sub := closure_into_through (B.land.potential.smooth t).continuous hm
    ((h t).2 (B.unsolved _ (B.sub ht))) (hp t ht).plus_closure (hf t ht).mem
  obtain ⟨x,hx⟩ := part_nonempty hm
  have ex : x = w := Set.mem_singleton_iff.mp (eq ▸ sub (subset_closure hx))
  exact (show V t x < a from (part_subset hm hx).2).ne (by rw [ex,B.level t (B.sub ht)])

#print axioms forks
end Block
end UE.Game
