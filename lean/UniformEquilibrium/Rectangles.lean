import UniformEquilibrium.FillRectangle

/-! Complete classification of the ordinary top equilibria in a saddle
block. The rectangles are disjoint, carry constant best-response sets,
and have at most one controller. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x y : Mix A s}
    {u : S → I → ℝ} {M : ∀ i, Finset (A s i)}

section
omit [Fintype I] [Fintype S] [DecidableEq I]
theorem full_support (hn : ∀ i, (M i).Nonempty) :
    ∃ z ∈ rectangle M, ∀ i, 1 < (M i).card → ∃ d, 0 < (z i).mass d ∧ (z i).mass d ≠ 1 := by
  have hp (i) : 0 < ((M i).card : ℝ) := by exact_mod_cast card_pos.mpr (hn i)
  let z : Mix A s := fun i =>
    { mass := fun d => if d ∈ M i then 1 / ((M i).card : ℝ) else 0
      pos := fun d => by split; exact (one_div_pos.mpr (hp i)).le; exact le_rfl
      total := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel (hp i).ne' }
  refine ⟨z, ?_, ?_⟩
  · intro i d hd
    by_contra hn
    simp [z, hn] at hd
  intro i hi
  obtain ⟨d,hd⟩ := hn i
  have he : 1 < ((M i).card : ℝ) := by exact_mod_cast hi
  exact ⟨d, by simpa [z,hd] using one_div_pos.mpr (hp i),
    by
      have hl : 1 / ((M i).card : ℝ) < 1 := (div_lt_iff₀ (hp i)).mpr (by linarith)
      simpa only [z,hd,↓reduceIte] using hl.ne⟩

theorem pure_mem {a : Joint A s} (ha : ∀ i, a i ∈ M i) :
    (fun i => Discounted.pure (a i)) ∈ rectangle M := by
  intro i d hd
  by_cases eq : d = a i
  · exact eq.symm ▸ ha i
  simp [Discounted.pure,eq] at hd
end

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem classify (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) : B.Rect s e (G.allowed H x) := by
  let M := G.allowed H x
  have hn (i) : (M i).Nonempty := by
    obtain ⟨d,pd⟩ := (x i).some_mass
    exact ⟨d,stay.allowed i d pd⟩
  have fill' (y) (hy : y ∈ rectangle M) := B.fill hs hx stay down hy
  have st (y) (hy : y ∈ rectangle M) := (B.remains hs hx stay down).stay hy
  have equal (y) (hy : y ∈ rectangle M) := B.same_actions hs hx stay down hy (fill' y hy)
  have ok (y) (hy : y ∈ rectangle M) := B.safe hs (fill' y hy) (st y hy)
  obtain ⟨z,hz,pos⟩ := full_support hn
  refine ⟨hn, ?_, fun y hy => ⟨(ok y hy).1, fill' y hy⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy i d
    rw [← equal y hy]
    exact B.best_set hs (fill' y hy) (st y hy) down i d
  · intro y hy i d
    rw [← equal y hy]
    exact mem_allowed i d
  · intro a ha
    obtain ⟨t,pt⟩ := (G.move s a).some_mass
    exact ⟨t, B.corners hs hx stay down a ha t pt,
      B.region.deterministic hs (ok _ (pure_mem ha)) down a
        (prod_pos fun i _ => by simp [Discounted.pure]) t pt⟩
  · intro i j hi hj
    by_contra ne
    obtain ⟨d, hd, nd⟩ := pos i hi
    obtain ⟨f, hf, nf⟩ := pos j hj
    exact (B.region.one_controller hs (ok _ hz) down ne d f hd hf).elim nd nf
  · intro i hi eq
    obtain ⟨d, hd, nd⟩ := pos i hi
    exact nd (B.region.zero_coordinate hs (ok _ hz) down i eq d hd)

omit B in
theorem Rect.identify {B : Block D η c V H C b w u} (R : B.Rect s e M)
    (hy : y ∈ rectangle M) : M = G.allowed H y := by
  funext i
  ext d
  exact (R.safe y hy i d).trans (mem_allowed _ _).symm

theorem rectangles (hs : s ∈ C) (down : Down D η V s w e) :
    ∃ J, B.Family s e J := by
  let J := univ.filter (B.Rect s e)
  have mem (M) : M ∈ J ↔ B.Rect s e M := mem_filter.trans (and_iff_right (mem_univ _))
  refine ⟨J, fun M hm => (mem M).mp hm, ?_, ?_⟩
  · intro M hm N hn ne
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact ne ((((mem M).mp hm).identify hy).trans (((mem N).mp hn).identify hy').symm)
  intro x hx
  rw [B.toPending.top_iff (B.sub hs) hx]
  constructor
  · intro stay
    exact ⟨_, (mem _).mpr (B.classify hs hx stay down), stay.allowed⟩
  rintro ⟨M, hM, hm⟩
  exact (((mem _).mp hM).play x hm).1.mono B.sub

#print axioms rectangles
end Block
end UE.Game
