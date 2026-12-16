import UniformEquilibrium.MorseWeights
import Mathlib.Topology.Ultrafilter

/-! Continuation of coordinate minima and simultaneous owner contacts.
The same compactness argument works from either side of a critical level. -/
noncomputable section
namespace UE.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} {T : Type*}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x α : I → ℝ} {a : ℝ} {C L : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}
variable {f : Filter T} {X : T → Set (I → ℝ)} {r : T → ℝ} {β : T → I → ℝ}

/-- The upper inclusion controls limit points. The lower inclusion
covers every fixed strict witness at the limiting level. -/
structure Approaches (X : T → Set (E)) (f : Filter T) (C : Set (E)) : Prop where
  outer : ∀ U, IsOpen U → closure C ⊆ U → ∀ᶠ n in f, closure (X n) ⊆ U
  inner : ∀ y ∈ C, ∀ᶠ n in f, y ∈ X n

theorem Approaches.mono (h : Approaches X f C) {g : Filter T} (hg : g ≤ f) :
    Approaches X g C :=
  ⟨fun U ho hu => (h.outer U ho hu).filter_mono hg,
    fun y hy => (h.inner y hy).filter_mono hg⟩

theorem Approaches.limit_mem [Fintype I] [NeBot f] (h : Approaches X f C) {z : T → I → ℝ}
    (hz : Tendsto z f (𝓝 x)) (hx : ∀ᶠ n in f, z n ∈ closure (X n)) : x ∈ closure C := by
  by_contra hn
  obtain ⟨U,hu,hU,hc⟩ := normal_exists_closure_subset isClosed_closure
    (isClosed_singleton (X := E) (x := x)).isOpen_compl
    (show closure C ⊆ {x}ᶜ by
      intro y hy he
      exact hn ((mem_singleton_iff.mp he) ▸ hy))
  have hs : ∀ᶠ n in f, z n ∈ closure U := by
    filter_upwards [h.outer U hu hU,hx] with n hn hn'
    exact subset_closure (hn hn')
  exact hc (isClosed_closure.mem_of_tendsto hz hs) (mem_singleton _)

theorem Approaches.minima (h : Approaches X f C) (ha : Minima C α)
    (hb : ∀ᶠ n in f, Minima (X n) (β n)) :
    Tendsto β f (𝓝 α) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have ho : IsOpen {z : E | l < z i} := isOpen_lt continuous_const (continuous_apply i)
    have hu : closure C ⊆ {z : E | l < z i} := fun z hz => hl.trans_le (ha.lower z hz i)
    filter_upwards [h.outer _ ho hu,hb] with n hn hn'
    obtain ⟨y,hy,hy'⟩ := hn'.attain i
    exact (show l < y i from hn hy).trans_eq hy'
  intro u hu
  obtain ⟨x,hx,hxi⟩ := ha.attain i
  have he : ∀ᶠ z : E in 𝓝 x, z i < u :=
    ((continuous_apply i).tendsto x).eventually (eventually_lt_nhds (hxi.trans_lt hu))
  obtain ⟨z,hz,hzc⟩ := mem_closure_iff_nhds.mp hx _ he
  filter_upwards [h.inner z hzc,hb] with n hn hn'
  exact (hn'.lower z (subset_closure hn) i).trans_lt hz

variable [Fintype I]

theorem approaches_above (hv : Continuous V) (hl : L ∈ parts (through V lo hi a))
    (hf : (parts (through V lo hi a)).Finite) (hr : Tendsto r f (𝓝[>] a))
    (hx : ∀ᶠ n in f, X n ∈ parts (below V lo hi (r n)) ∧ (L ∩ X n).Nonempty) :
    Approaches X f L := by
  obtain ⟨ht,hh⟩ := tendsto_nhdsWithin_iff.mp hr
  constructor
  · intro U ho hu
    filter_upwards [ht.eventually (upper_part_subset hv hl hf ho (subset_closure.trans hu)),hx]
      with n hn hn'
    exact hn _ hn'.1 hn'.2
  intro y hy
  filter_upwards [hh,hx] with n hn hn'
  obtain ⟨z,hz,hz'⟩ := hn'.2
  exact part_grow (through_below hn) hl hn'.1 hz hz' hy

theorem approaches_below (hv : Continuous V) (hc : C ∈ parts (below V lo hi a))
    (hr : Tendsto r f (𝓝[<] a)) (hz : x ∈ C)
    (hx : ∀ᶠ n in f, X n ∈ parts (below V lo hi (r n)) ∧ x ∈ X n) :
    Approaches X f C := by
  obtain ⟨ht,hh⟩ := tendsto_nhdsWithin_iff.mp hr
  constructor
  · intro U _ hu
    filter_upwards [hh,hx] with n hn hn'
    exact (closure_mono (part_grow (below_mono (le_of_lt hn)) hn'.1 hc hn'.2 hz)).trans hu
  intro y hy
  obtain ⟨b,hb,hb'⟩ := sooner hv hc hz hy
  filter_upwards [ht.eventually (eventually_gt_nhds hb),hx] with n hn hn'
  rw [part_eq hn'.1 hn'.2]
  exact connectedComponentIn_mono x (below_mono hn.le) hb'

#print axioms Approaches.minima
end UE.Morse
