import UniformEquilibrium.RectangleData

/-! The ordinary top equilibrium set fills each mixed rectangle. The
outside best responses remain strict at boundary points, where some
inside actions may have zero probability. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x y : Mix A s}
    {u : S → I → ℝ} {M : ∀ i, Finset (A s i)}

def interpolate (x y : Mix A s) (r : Set.Icc (0:ℝ) 1) : Mix A s := fun i =>
  { mass := fun d => (1-r.val) * (x i).mass d + r.val * (y i).mass d
    pos := fun d => add_nonneg (mul_nonneg (sub_nonneg.mpr r.2.2) ((x i).pos d))
      (mul_nonneg r.2.1 ((y i).pos d))
    total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, Law.total, Law.total]; ring }

section
omit [Fintype I] [Fintype S] [DecidableEq I]
theorem interpolate_cont (x y : Mix A s) : Continuous (interpolate x y) := by
  refine continuous_pi fun i => ?_
  have h : IsInducing (Law.mass (T := A s i)) := ⟨rfl⟩
  apply h.continuous_iff.mpr
  apply continuous_pi
  intro d
  simp only [Function.comp_def, interpolate]
  fun_prop

theorem interpolate_mem (hx : x ∈ rectangle M) (hy : y ∈ rectangle M)
    (r : Set.Icc (0:ℝ) 1) : interpolate x y r ∈ rectangle M := by
  intro i d hd
  by_contra hn
  have zx := le_antisymm (le_of_not_gt fun h => hn (hx i d h)) ((x i).pos d)
  have zy := le_antisymm (le_of_not_gt fun h => hn (hy i d h)) ((y i).pos d)
  simp [interpolate, zx, zy] at hd

theorem interpolate_zero (x y : Mix A s) : interpolate x y 0 = x := by
  funext i
  apply mass_injective
  funext d
  simp [interpolate]
theorem interpolate_one (x y : Mix A s) : interpolate x y 1 = y := by
  funext i
  apply mass_injective
  funext d
  simp [interpolate]
end

def Remains (G : Game A) (C : Finset S) (M : ∀ i, Finset (A s i)) :=
  ∀ a : Joint A s, (∀ i, a i ∈ M i) → ∀ t, 0 < (G.move s a).mass t → t ∈ C

theorem Remains.stay (h : G.Remains C M) (hx : x ∈ rectangle M) : G.Stays C x := by
  intro t ht
  by_contra hn
  have hz : (joint x).mean (fun a => (G.move s a).mass t) = 0 := by
    refine ((joint x).congr_support (g := fun _ => 0) ?_).trans ((joint x).const _)
    intro a ha
    exact le_antisymm (le_of_not_gt fun hp =>
      hn (h a (fun i => hx i _ (supported_coord ha i)) t hp)) ((G.move s a).pos t)
  exact ht.ne' hz

theorem Remains.sub (h : G.Remains C M) (hx : x ∈ rectangle M) (i : I) :
    M i ⊆ G.allowed C x i := by
  intro d hd
  apply (mem_allowed _ _).mpr
  apply h.stay
  intro j z hz
  by_cases hj : j = i
  · subst j
    rw [Function.update_self] at hz
    by_cases ne : z = d
    · exact ne.symm ▸ hd
    simp [Discounted.pure, ne] at hz
  rw [Function.update_of_ne hj] at hz
  exact hx j z hz

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem remains (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) :
    G.Remains H (G.allowed H x) :=
  fun a ha t ht => B.sub (B.corners hs hx stay down a ha t ht)

theorem same_actions (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (hy : y ∈ rectangle (G.allowed H x))
    (eq : y ∈ eqSet (G.ordinary s u)) :
    G.allowed H y = G.allowed H x := by
  have hr := B.remains hs hx stay down
  have left := hr.sub hy
  have right := B.remains hs eq (hr.stay hy) down
  have hx' : x ∈ rectangle (G.allowed H y) := fun i d hd => left i (stay.allowed i d hd)
  exact funext fun i => Subset.antisymm (right.sub hx' i) (left i)

theorem fill (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (hy : y ∈ rectangle (G.allowed H x)) :
    y ∈ eqSet (G.ordinary s u) := by
  let R := Set.Icc (0:ℝ) 1
  let z := interpolate x y
  let P : Set R := {r | ∀ i d, G.ordinary s u (z r) i d ≤ w i}
  have inside (r : R) := interpolate_mem stay.allowed hy r
  have hr := B.remains hs hx stay down
  have val (r : R) (i : I) (d : A s i) (hd : d ∈ G.allowed H x i) :
      G.ordinary s u (z r) i d = w i := score_eq B.fixed (hr.sub (inside r) i hd)
  have eq (r : R) (hp : r ∈ P) : z r ∈ eqSet (G.ordinary s u) := by
    intro i d hd b
    exact (hp i b).trans_eq (val r i d (inside r i d hd)).symm
  have cont (i : I) (d : A s i) : Continuous (fun r : R => G.ordinary s u (z r) i d) :=
    (continuous_play_mean i (fun a => (G.move s a).mean (fun t => u t i)) d).comp
      (interpolate_cont x y)
  have cl : IsClosed P := by
    have ep : P = ⋂ i, ⋂ d, {r : R | G.ordinary s u (z r) i d ≤ w i} := by
      ext r
      simp only [P, Set.mem_iInter]
      exact Iff.rfl
    rw [ep]
    exact isClosed_iInter fun i => isClosed_iInter fun d =>
      isClosed_le (cont i d) continuous_const
  have op : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun r hr' => ?_
    have he := eq r hr'
    have hh := B.best_set hs he (hr.stay (inside r)) down
    rw [B.same_actions hs hx stay down (inside r) he] at hh
    change ∀ᶠ v in 𝓝 r, ∀ i d, G.ordinary s u (z v) i d ≤ w i
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ G.allowed H x i
    · exact Eventually.of_forall fun v => (val v i d hd).le
    have lt : G.ordinary s u (z r) i d < w i := by
      by_contra! h
      exact hd ((hh i d).mpr (fun j => (hr' i j).trans h))
    exact (cont i d).continuousAt.eventually (ge_mem_nhds lt)
  have p0 : (0 : R) ∈ P := by
    intro i d
    change G.ordinary s u (interpolate x y 0) i d ≤ w i
    rw [interpolate_zero]
    exact (G.no_improvement hx i d).trans_eq (congrFun (stay.constant B.fixed) i)
  have all := (show IsClopen P from ⟨cl,op⟩).eq_univ ⟨0,p0⟩
  have out := eq 1 (by rw [all]; trivial)
  simpa only [z, interpolate_one] using out

#print axioms fill
end Block
end UE.Game
