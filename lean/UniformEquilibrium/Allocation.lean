import UniformEquilibrium.Index
import UniformEquilibrium.Landscape
import UniformEquilibrium.MorseComponents

/-! Indices of ordinary equilibria classified by their output component.
Clopen graph separation gives both constancy on input tuples and
local constancy near arbitrary inputs whose equilibria have strict outputs. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}

def selected (G : Game A) (s : S) (u : S → I → ℝ) (C : Set (I → ℝ)) : Set (Mix A s) :=
  {x | x ∈ eqSet (G.ordinary s u) ∧ G.output u x ∈ C}

def allocation (G : Game A) (s : S) (u : S → I → ℝ) (C : Set (I → ℝ)) : ℝ :=
  ind (G.ordinary s u) (G.selected s u C)

omit [∀ s i, Nonempty (A s i)] in
theorem ordinary_continuous (G : Game A) (s : S) (u : S → I → ℝ) :
    Continuous (G.ordinary s u) :=
  (G.continuous_ordinary s).comp (continuous_const.prodMk continuous_id)

theorem isClosed_ordinary (G : Game A) (s : S) :
    IsClosed {q : (S → I → ℝ) × Mix A s | q.2 ∈ eqSet (G.ordinary s q.1)} := by
  simp_rw [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun q : (S → I → ℝ) × Mix A s => G.ordinary s q.1)
    continuous_snd (G.continuous_ordinary s)) continuous_snd

/-- All equilibrium outputs lie in the stated set. -/
def mapsTo (G : Game A) (s : S) (u : S → I → ℝ) (T : Set (I → ℝ)) : Prop :=
  ∀ x ∈ eqSet (G.ordinary s u), G.output u x ∈ T

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_eq (h : G.mapsTo s u C) : G.selected s u C = eqSet (G.ordinary s u) :=
  Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩

theorem mapsTo.one (h : G.mapsTo s u C) : G.allocation s u C = 1 := by
  rw [allocation, h.selected_eq, ind_all (G.ordinary_continuous s u)]

variable {f : (I → ℝ) → ℝ} {l r : I → ℝ}

set_option maxHeartbeats 450000
theorem selected_closed {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : ∀ p, G.mapsTo s (w p) (below f l r a)) :
    IsClosed {q : P × Mix A s | q.2 ∈ G.selected s (w q.1) C} ∧
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ G.selected s (w q.1) C} := by
  have hc : Continuous (fun q : P × Mix A s => (w q.1, q.2)) :=
    (hw.comp continuous_fst).prodMk continuous_snd
  have he : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1))} :=
    (G.isClosed_ordinary s).preimage hc
  have ho := (G.continuous_output s).comp hc
  simp only [Function.comp_def] at ho
  constructor
  · have eq : {q : P × Mix A s | q.2 ∈ G.selected s (w q.1) C} =
        {q | q.2 ∈ eqSet (G.ordinary s (w q.1))} ∩
        (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure C := by
      ext q
      exact ⟨fun hx => ⟨hx.1, subset_closure hx.2⟩,
        fun hx => ⟨hx.1, part_mem_of_closure hp (h _ _ hx.1) hx.2⟩⟩
    rw [eq]
    exact he.inter (isClosed_closure.preimage ho)
  · have eq : {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ G.selected s (w q.1) C} =
        {q | q.2 ∈ eqSet (G.ordinary s (w q.1))} ∩
        (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure (below f l r a \ C) := by
      ext q
      refine ⟨fun hx => ⟨hx.1, subset_closure ⟨h _ _ hx.1, fun hy => hx.2 ⟨hx.1, hy⟩⟩⟩, ?_⟩
      rintro ⟨hx, hy⟩
      refine ⟨hx, fun hz => ?_⟩
      obtain ⟨O, hO, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hz.2)
      obtain ⟨y, hyO, hy', hyn⟩ := mem_closure_iff_nhds.mp hy O hO
      exact hyn (hs ⟨hyO, hy'.1⟩)
    rw [eq]
    exact he.inter (isClosed_closure.preimage ho)

theorem isolated_selected (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    Isolated (G.ordinary s u) (G.selected s u C) := by
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun _ : Unit => u) continuous_const hf hp (fun _ => h)
  have hc : Continuous (fun x : Mix A s => ((),x)) := continuous_const.prodMk continuous_id
  exact ⟨fun _ hx => hx.1, h₁.preimage hc, h₂.preimage hc⟩

theorem allocation_constant {Q : Set (S → I → ℝ)} (hQ : IsPreconnected Q)
    (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : ∀ w ∈ Q, G.mapsTo s w (below f l r a)) (hu : u ∈ Q) (hv : v ∈ Q) :
    G.allocation s u C = G.allocation s v C := by
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun t : Q => t.val)
    continuous_subtypeVal hf hp (fun t => h _ t.property)
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_constant (G := fun t : Q => G.ordinary s t.val) (B := fun t => G.selected s t.val C)
    hc (fun _ _ hx => hx.1) h₁ h₂ ⟨u,hu⟩ ⟨v,hv⟩

theorem allocation_eventually (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    ∀ᶠ v in 𝓝 u, G.mapsTo s v (below f l r a) → G.allocation s v C = G.allocation s u C := by
  let Q := {v | G.mapsTo s v (below f l r a)}
  apply (eventually_nhdsWithin_iff (s := Q) (p := fun v => G.allocation s v C = G.allocation s u C)).mp
  rw [nhdsWithin_eq_map_subtypeVal (show u ∈ Q from h),
    eventually_map]
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun t : Q => t.val)
    continuous_subtypeVal hf hp (fun t => t.property)
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_locally_constant (G := fun t : Q => G.ordinary s t.val)
    (B := fun t => G.selected s t.val C)
    hc (fun _ _ hx => hx.1) h₁ h₂ ⟨u,h⟩

theorem eventually_strict (hf : Continuous f)
    (h : ∀ x ∈ eqSet (G.ordinary s u), f (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ eqSet (G.ordinary s v), f (G.output v x) < a := by
  have he : ∀ᶠ v in 𝓝 u, ∀ x ∈ (Set.univ : Set (Mix A s)),
      x ∈ eqSet (G.ordinary s v) → f (G.output v x) < a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun v x => x ∈ eqSet (G.ordinary s v) → f (G.output v x) < a) ?_
    intro x _
    by_cases hx : x ∈ eqSet (G.ordinary s u)
    · filter_upwards [(hf.comp (G.continuous_output s)).continuousAt.eventually
        (gt_mem_nhds (h x hx))] with q hq
      exact fun _ => hq
    · filter_upwards [(G.isClosed_ordinary s).isOpen_compl.mem_nhds
        (show (u,x) ∈ _ from hx)] with q hq
      exact fun h => (hq h).elim
  exact he.mono (fun _ hv x => hv x (Set.mem_univ _))

theorem allocation_stable (H : G.Landscape D η c V) (hu : D.Inputs η u)
    (hp : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (h : ∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, D.Inputs η v → G.allocation s v C = G.allocation s u C := by
  have hf := (H.potential.smooth s).continuous
  have hm : G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) := by
    exact fun x hx => ⟨D.box_eq η s ▸ hu.output H.small.1.le hx, h x hx⟩
  filter_upwards [allocation_eventually hf hp hm, eventually_strict hf h] with v hv hv' hw
  exact hv (fun x hx => ⟨D.box_eq η s ▸ hw.output H.small.1.le hx, hv' x hx⟩)

namespace Data

def Tuple (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) : Prop :=
  ∀ t, (G.Statewise t → U t = {D.v t}) ∧
    (¬ G.Statewise t → U t ∈ parts (below (V t) (D.lo η t) (G.high t) a))

namespace Tuple



omit [∀ s i, Nonempty (A s i)] in
theorem nonempty (h : D.Tuple η V a U) (t : S) : (U t).Nonempty := by
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    exact Set.singleton_nonempty _
  exact part_nonempty ((h t).2 ht)

omit [∀ s i, Nonempty (A s i)] in
theorem preconnected (h : D.Tuple η V a U) : IsPreconnected (Set.univ.pi U) := by
  refine isPreconnected_univ_pi fun t => ?_
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    exact isPreconnected_singleton
  exact part_preconnected ((h t).2 ht)

def pick (h : D.Tuple η V a U) (t : S) : I → ℝ := (h.nonempty t).choose

omit [∀ s i, Nonempty (A s i)] in
theorem pick_mem (h : D.Tuple η V a U) (t : S) : h.pick t ∈ U t :=
  (h.nonempty t).choose_spec

omit [∀ s i, Nonempty (A s i)] in
theorem inputs (h : D.Tuple η V a U) (hu : ∀ t, u t ∈ U t) : D.Inputs η u := by
  intro t
  constructor
  · intro ht
    simpa only [(h t).1 ht, Set.mem_singleton_iff] using hu t
  intro ht
  rw [D.box_eq]
  exact (part_subset ((h t).2 ht) (hu t)).1

omit [∀ s i, Nonempty (A s i)] in
theorem outputs (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (s : S) :
    G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) := by
  intro x hx
  have hw := h.inputs hu
  exact ⟨D.box_eq η s ▸ hw.output H.small.1.le hx,
    H.potential.strict H.small.1.le H.small.2.le hw hx ha
      (fun t ht => (part_subset ((h t).2 ht) (hu t)).2)⟩

def N (h : D.Tuple η V a U) (s : S) := G.allocation s h.pick (U s)

theorem N_eq (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s) :
    h.N s = G.allocation s u (U s) :=
  allocation_constant h.preconnected (H.potential.smooth s).continuous ((h s).2 hs)
    (fun _ hw => h.outputs H ha (fun t => hw t (Set.mem_univ _)) s)
    (fun t _ => h.pick_mem t) (fun t _ => hu t)

theorem isolated (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s) :
    Isolated (G.ordinary s u) (G.selected s u (U s)) :=
  isolated_selected (H.potential.smooth s).continuous ((h s).2 hs) (h.outputs H ha hu s)

#print axioms N_eq
#print axioms allocation_stable
end Tuple
end Data
end UE.Game

