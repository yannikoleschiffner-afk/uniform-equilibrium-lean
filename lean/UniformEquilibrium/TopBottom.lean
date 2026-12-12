import UniformEquilibrium.TopRows
import UniformEquilibrium.ExitRatio

/-! Localize the fixed-cutoff tests before perturbing. At a bottom
component the support rectangle criterion bounds its total escape
probability by a fixed multiple of the original hazard. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}

def Bottom (E : S → S → Prop) (C B : Finset S) : Prop :=
  B.Nonempty ∧ B ⊆ C ∧ (∀ s ∈ B, ∀ t, E s t → t ∈ B) ∧
  ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen E s t

omit [Fintype S] in
theorem bottom_exists (E : S → S → Prop) (h : ∀ s t, E s t → t ∈ C)
    (hc : C.Nonempty) : ∃ B, Bottom E C B := by
  let reach (s : S) := C.filter (fun t => Relation.ReflTransGen E s t)
  obtain ⟨r,hr,hmin⟩ := exists_min_image C (fun s => (reach s).card) hc
  have self : r ∈ reach r := mem_filter.mpr ⟨hr,.refl⟩
  refine ⟨reach r,⟨r,self⟩,filter_subset _ _,?_,?_⟩
  · intro s hs t he
    exact mem_filter.mpr ⟨h s t he,(mem_filter.mp hs).2.tail he⟩
  · intro s hs t ht
    have sub : reach s ⊆ reach r := fun u hu =>
      mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hs).2.trans (mem_filter.mp hu).2⟩
    have eq := eq_of_subset_of_card_le sub (hmin _ (mem_filter.mp hs).1)
    have h' : t ∈ reach s := eq.symm ▸ ht
    exact (mem_filter.mp h').2

def Esc (G : Game A) (C : Finset S) (s : S) (z : Joint A s) :=
  (G.move s z).mean (outside C)

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_nonneg (s : S) (z : Joint A s) : 0 ≤ Esc G C s z :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_pos (s : S) (z : Joint A s) :
    0 < Esc G C s z ↔ ∃ t, 0 < (G.move s z).mass t ∧ t ∉ C := by
  constructor
  · intro h
    by_contra! h'
    have hz : Esc G C s z = 0 :=
      (Law.congr_support _ fun t ht => ite_eq_left (h' t ht)).trans (Law.const _ _)
    exact h.ne' hz
  rintro ⟨t,ht,hn⟩
  have h := single_le_sum (f := fun u => (G.move s z).mass u * outside C u)
    (fun u _ => mul_nonneg ((G.move s z).pos _) (show 0 ≤ outside C u by
      unfold outside; split <;> norm_num)) (mem_univ t)
  exact lt_of_lt_of_le (by simpa [outside,hn] using ht) h

def raw {s : S} (x : Mix A s) : ExitRatio.Marginals (A s) := fun i => (x i).mass

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_cont {s : S} : Continuous (raw (A := A) (s := s)) :=
  continuous_pi fun i => continuous_pi fun d => (continuous_mass d).comp (continuous_apply i)

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_box {s : S} (x : Mix A s) : ExitRatio.InBox (raw x) :=
  fun i a => ⟨(x i).pos a,mass_le_one _ _⟩

theorem hazard_prob (s : S) (x : Mix A s) :
    hazard G C x = ExitRatio.prob (Esc G C s) (raw x) :=
  transition_mean _ _

theorem hazard_mono (sub : B ⊆ C) (s : S) (x : Mix A s) :
    hazard G C x ≤ hazard G B x := by
  refine Law.mono _ fun t => ?_
  unfold outside
  by_cases hb : t ∈ B
  · simp [hb,sub hb]
  simp only [hb,↓reduceIte]
  split <;> norm_num

namespace Family
variable (F : Family G m c C)

/-- The graph uses the actual zero sets, including their support enlargements. -/
def edge (s t : S) : Prop :=
  s ∈ C ∧ t ∈ C ∧ ∃ x ∈ F.Z s, ∃ a : Joint A s, 0 < (G.move s a).mass t ∧
    ∀ z : Joint A s, (∀ i, 0 < (x i).mass (z i) ∨ z i = a i) →
      ∀ u, 0 < (G.move s z).mass u → u ∈ C

theorem bottom (hc : C.Nonempty) : ∃ B, Bottom F.edge C B :=
  bottom_exists F.edge (fun _ _ h => h.2.1) hc

variable (hB : Bottom F.edge C B)
include hB

theorem rectangle (s : S) (hs : s ∈ B) (x : Mix A s) (hx : x ∈ F.Z s) :
    ExitRatio.Rectangle (Esc G B s) (Esc G C s) (raw x) := by
  intro a ha
  obtain ⟨t,ht,hn⟩ := (esc_pos _ _).mp ha
  by_contra! h
  have stay (z : Joint A s) (hz : ∀ i, 0 < (x i).mass (z i) ∨ z i = a i)
      (u : S) (hu : 0 < (G.move s z).mass u) : u ∈ C := by
    by_contra notin
    have bad := h z ((esc_pos _ _).mpr ⟨u,hu,notin⟩)
    obtain ⟨i,hi,hl⟩ := bad
    exact (hz i).elim (fun p => p.not_ge hl) hi
  have hc := stay a (fun _ => Or.inr rfl) t ht
  exact hn (hB.2.2.1 s hs t ⟨hB.2.1 hs,hc,x,hx,a,ht,stay⟩)

theorem ratios (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ B, ∀ x ∈ F.Z s, ∀ᶠ y in 𝓝 x,
      hazard G B y ≤ k * hazard G C y := by
  have local' (s : S) : ∃ k : ℝ, 0 ≤ k ∧
      (s ∈ B → ∀ x ∈ F.Z s, ∀ᶠ y in 𝓝 x, hazard G B y ≤ k * hazard G C y) := by
    by_cases hs : s ∈ B
    · have h := (compact s (hB.2.1 hs)).image raw_cont
      obtain ⟨k,hk,h'⟩ := ExitRatio.uniform_ratio (f := Esc G B s) (g := Esc G C s)
        h (esc_nonneg s) (by
          rintro _ ⟨x,hx,rfl⟩
          exact F.rectangle hB s hs x hx)
      refine ⟨k,hk,?_⟩
      intro _ x hx
      filter_upwards [(raw_cont.tendsto x).eventually (h' (raw x) ⟨x,hx,rfl⟩)] with y hy
      rw [hazard_prob,hazard_prob]
      exact hy (raw_box y)
    exact ⟨0,le_rfl,fun h => (hs h).elim⟩
  choose k hk ok using local'
  have sk := sum_nonneg (s := univ) (fun s _ => hk s)
  refine ⟨(∑ s, k s) + 1,by positivity,?_⟩
  intro s hs x hx
  filter_upwards [ok s hs x hx] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := k) (fun t _ => hk t) (mem_univ s)).trans
      (le_add_of_nonneg_right zero_le_one)) (hazard_nonneg _))


theorem connected : ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (SafeEdge G m B) s t := by
  intro s hs t ht
  have move (u v : S) (hu : u ∈ B) (e : F.edge u v) : SafeEdge G m B u v := by
    have hv := hB.2.2.1 u hu v e
    obtain ⟨hc,_,x,hx,a,ha,stay⟩ := e
    have safe (z : Joint A u) (hz : ∀ i, 0 < (x i).mass (z i) ∨ z i = a i)
        (y : S) (hy : 0 < (G.move u z).mass y) : y ∈ B := by
      have hh (q : Joint A u) (hq : ∀ i, 0 < (x i).mass (q i) ∨ q i = z i) :
          ∀ y, 0 < (G.move u q).mass y → y ∈ C := by
        apply stay
        intro i
        rcases hq i with h | h
        · exact Or.inl h
        rw [h]
        exact hz i
      exact hB.2.2.1 u hu y ⟨hc,stay z hz y hy,x,hx,z,hy,hh⟩
    have good : Good G m B 0 u x := by
      refine ⟨(F.safe u hc _ hx).1,?_⟩
      intro y hy
      by_contra hn
      have zero : (joint x).mean (fun z => (G.move u z).mass y) ≤
          (joint x).mean (fun _ => 0) := by
        exact Law.mono_support _ fun z hz => le_of_not_gt fun h =>
          hn (safe z (fun i => Or.inl (action_of_pos hz i)) y h)
      rw [Law.const] at zero
      exact hy.not_ge zero
    exact ⟨hu,hv,x,a,good,ha,safe⟩
  have pass (u : S) (p : Relation.ReflTransGen F.edge s u) :
      u ∈ B ∧ Relation.ReflTransGen (SafeEdge G m B) s u := by
    induction p with
    | refl => exact ⟨hs,.refl⟩
    | tail _ e ih => exact ⟨hB.2.2.1 _ ih.1 _ e,ih.2.tail (move _ _ ih.1 e)⟩
  exact (pass t (hB.2.2.2 s hs t ht)).2

theorem restrict_stable (stable : Robust C F.g F.Z) : Robust B F.g F.Z := by
  intro U hu
  let V (s : S) : Set (Mix A s) := if s ∈ B then U s else Set.univ
  have hv (s : S) (_ : s ∈ C) (x : Mix A s) (hx : x ∈ F.Z s) : V s ∈ 𝓝 x := by
    unfold V
    split
    · next hs => exact hu s hs x hx
    exact univ_mem
  obtain ⟨η,hη,ok⟩ := stable V hv
  refine ⟨η,hη,?_⟩
  intro Δ hc hd
  obtain ⟨X,hX⟩ := ok Δ hc hd
  exact ⟨X,fun s hs => ⟨by simpa [V,hs] using (hX s (hB.2.1 hs)).1,
    (hX s (hB.2.1 hs)).2⟩⟩

theorem rows (stable : Robust C F.g F.Z) (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    Nonempty (Rows G m c B) := by
  obtain ⟨k,hk,h⟩ := F.ratios hB compact
  have safe (s : S) (hs : s ∈ B) (x : Mix A s) (hx : x ∈ F.Z s) : Good G m B 0 s x := by
    have good := F.safe s (hB.2.1 hs) x hx
    refine ⟨good.1,hazard_closed ?_⟩
    have bound := (h s hs x hx).self_of_nhds
    rwa [hazard_zero good.2,mul_zero] at bound
  refine ⟨{
    common := fun s hs => F.common s (hB.2.1 hs)
    bounded := F.bounded
    g := F.g
    Z := F.Z
    safe := safe
    stable := F.restrict_stable hB stable
    connect := F.connected hB
    tilt := F.tilt
    continuous := F.continuous
    own := fun s hs => F.own s (hB.2.1 hs)
    dominates := fun s hs => F.dominates s (hB.2.1 hs)
    l := F.l
    pos := F.pos
    d := F.d / k
    dpos := div_pos F.dpos hk
    a := F.a
    apos := F.apos
    K := F.K
    nonneg := F.nonneg
    localTest := ?_
  }⟩
  intro s hs x hx
  filter_upwards [F.localTest s (hB.2.1 hs) x hx,h s hs x hx] with y hy hb
  constructor
  · intro i f Y hY hf
    exact (hy.1 i f Y hY hf).trans (mul_le_mul_of_nonneg_left
      (hazard_mono hB.2.1 s y) (mul_nonneg F.nonneg hY))
  · intro near
    refine (hy.2 near).trans ?_
    have ratio := mul_le_mul_of_nonneg_left hb (div_pos F.dpos hk).le
    rw [← mul_assoc,div_mul_cancel₀ _ hk.ne'] at ratio
    linarith only [ratio]

#print axioms rows
end Family
end UE.Game.Top
