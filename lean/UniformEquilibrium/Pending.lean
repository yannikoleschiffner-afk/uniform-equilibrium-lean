import UniformEquilibrium.Determinism
import UniformEquilibrium.TopBottom

/-! A simultaneous critical level. Products in the auxiliary graph have
a larger allowance than any top equilibrium. A sink of this graph stays
closed under all small perturbations that remain in the pending set. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ}

structure Pending (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (H : Finset S) (b : ℝ) (w : I → ℝ) (u : S → I → ℝ) : Prop where
  land : Landscape D η c V
  height : 0 < b
  unsolved : ∀ t ∈ H, ¬ G.Statewise t
  level : ∀ t ∈ H, V t w = b
  stat : ∀ t ∈ H, Morse.Stationary (V t) (D.lo η t) (G.high t) w
  inputs : D.Inputs η u
  fixed : ∀ t ∈ H, u t = w
  low : ∀ t ∉ H, G.live V t (u t) < b
  inside : ∀ t ∉ H, ∀ i, D.m t i - η < u t i

/-- Closure under the enlarged graph is stronger than closure under the
top equilibria alone. -/
structure Block (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (H C : Finset S) (b : ℝ) (w : I → ℝ) (u : S → I → ℝ)
    extends Pending D η c V H b w u : Prop where
  bottom : Top.Bottom (G.Edge D.m w (3*η) H) H C

namespace Pending
variable (P : Pending D η c V H b w u)

include P
theorem block (hne : H.Nonempty) : ∃ C, Block D η c V H C b w u := by
  obtain ⟨B,hB⟩ := Top.bottom_exists (G.Edge D.m w (3*η) H)
    (fun s t h => by obtain ⟨_,x,hx,hp⟩ := h; exact hx.1 t hp) hne
  exact ⟨B, P, hB⟩

theorem box {t} (ht : t ∈ H) : w ∈ D.box η t := by
  rw [← P.fixed t ht]
  exact P.inputs.box P.land.small.1.le t

theorem inputs_le (t) (ht : ¬ G.Statewise t) : V t (u t) ≤ b := by
  by_cases hm : t ∈ H
  · rw [P.fixed t hm, P.level t hm]
  simpa only [live, ht, ↓reduceIte] using (P.low t hm).le

theorem top_iff (hs : s ∈ H) (hx : x ∈ eqSet (G.ordinary s u)) :
    V s (G.output u x) = b ↔ G.Stays H x := by
  constructor
  · intro he t ht
    have top := (P.land.potential.closed P.land.small.1.le P.land.small.2.le
      P.inputs hx P.height P.inputs_le).2 he.ge t ht
    by_contra hn
    have lo := P.low t hn
    simp only [live, top.1, ↓reduceIte, top.2.1, lt_self_iff_false] at lo
  intro stay
  have eq : G.output u x = w := by
    funext i
    exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [P.fixed t (stay t ht)])).trans ((transition G x).const _)
  rw [eq, P.level s hs]

theorem top_safe (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x) :
    G.Admits D.m w η H x := by
  refine ⟨stay, fun i d => ?_⟩
  have he : G.output u x i = w i :=
    ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [P.fixed t (stay t ht)])).trans ((transition G x).const _)
  simpa only [he] using P.inputs.safe P.land.small.1.le hx i d

end Pending

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem sub : C ⊆ H := B.bottom.2.1

theorem close (hs : s ∈ C) (hx : G.Admits D.m w (3*η) H x) : G.Stays C x :=
  fun t ht => B.bottom.2.2.1 s hs t ⟨B.sub hs, x, hx, ht⟩

theorem region : Region D η c V C w := by
  refine ⟨B.land, fun t ht => B.unsolved t (B.sub ht),
    fun _ ht => B.toPending.box (B.sub ht), ?_⟩
  intro r hr t ht
  have aux {v : S} (p : Relation.ReflTransGen (G.Edge D.m w (3*η) H) r v) :
      v ∈ C ∧ Relation.ReflTransGen (G.Edge D.m w (3*η) C) r v := by
    induction p with
    | refl => exact ⟨hr, .refl⟩
    | @tail a v _ h ih =>
      obtain ⟨_, y, hy, hv⟩ := h
      have st := B.close ih.1 hy
      exact ⟨st v hv, ih.2.tail ⟨ih.1, y, ⟨st, hy.2⟩, hv⟩⟩
  exact (aux (B.bottom.2.2.2 r hr t ht)).2

theorem safe (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x) :
    G.Admits D.m w (3*η) C x := by
  have ad := B.toPending.top_safe hx stay
  have hd : G.Admits D.m w (3*η) H x :=
    ⟨stay, fun i d => (ad.2 i d).trans (by linarith only [B.land.small.1])⟩
  exact ⟨B.close hs hd, hd.2⟩

theorem shared_floor (hs : s ∈ C) (i : I) (hw : w i = D.lo η s i)
    (t : S) (ht : t ∈ C) : w i = D.lo η t i := by
  have ps := B.sub hs
  have pt := B.sub ht
  have bs := B.toPending.box ps
  have bt := B.toPending.box pt
  rw [Data.box_eq] at bs bt
  have crit := (B.stat s ps).critical bs
  have normal := B.land.generic.normal_ne crit
    (j := i) (fun hi => (Morse.mem_free.mp hi).1.ne hw.symm)
  have he := B.land.potential.common B.region.unsolved B.region.box B.land.small.1
    B.land.small.2.le B.region.comm hs ht
  have ne : w i < G.high t i := hw ▸ D.nondegenerate B.land.small.1.le s i
  by_contra hn
  have hi := Morse.mem_free.mpr ⟨lt_of_le_of_ne (bt.1 i) (Ne.symm hn), ne⟩
  have hz := ((B.stat t pt).critical bt).2.2 i hi
  rw [he.fderiv_eq] at normal
  exact normal hz

#print axioms shared_floor
end Block
end UE.Game
