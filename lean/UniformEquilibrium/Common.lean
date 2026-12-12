import UniformEquilibrium.Heights

/-! Communication under products that keep play inside a class forces
all of its state potentials to agree on a full neighborhood. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s t : S}

def Stays (C : Finset S) (x : Mix A s) : Prop :=
  ∀ t, 0 < (transition G x).mass t → t ∈ C

def Admits (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) (x : Mix A s) : Prop :=
  G.Stays C x ∧ ∀ i d, G.ordinary s m x i d ≤ w i + r

def Edge (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) (s t : S) : Prop :=
  s ∈ C ∧ ∃ x : Mix A s, G.Admits m w r C x ∧ 0 < (transition G x).mass t

def Communicates (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) : Prop :=
  ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (G.Edge m w r C) s t

variable {G} {C : Finset S} {x : Mix A s} {y w : I → ℝ} {D : G.Data}
    {η c : ℝ} {V : S → (I → ℝ) → ℝ}

theorem reachable {a : Joint A s} (ha : 0 < (joint x).mass a) (ht : 0 < (G.move s a).mass t) :
    0 < (transition G x).mass t :=
  lt_of_lt_of_le (mul_pos ha ht)
    (single_le_sum (f := fun b => (joint x).mass b * (G.move s b).mass t)
      (fun b _ => mul_nonneg ((joint x).pos b) ((G.move s b).pos t)) (mem_univ a))

theorem Stays.on_path {u : S → I → ℝ} (h : G.Stays C x) (hu : ∀ t ∈ C, u t = y)
    (i : I) (d : A s i) (hd : 0 < (x i).mass d) : G.ordinary s u x i d = y i := by
  refine ((play i x d).congr_support (g := fun _ => y i) ?_).trans ((play i x d).const _)
  intro a ha
  have hp := (supported_play ha).2.mpr hd
  refine ((G.move s a).congr_support (g := fun _ => y i) ?_).trans ((G.move s a).const _)
  intro t ht
  rw [hu t (h _ (reachable hp ht))]

/-- Outside C any legal labels can be used, since none of those states
is reached under any supported individual action. -/
theorem Admits.nearby {u : S → I → ℝ} (h : G.Admits D.m w (3*η) C x)
    (hη : 0 ≤ η) (ly : ∀ i, |y i - w i| ≤ η)
    (hu : ∀ t ∈ C, u t = y) (lab : ∀ t, G.Label D.m η t (u t)) :
    G.Feasible D.m η x (fun _ => u) y := by
  refine ⟨fun _ _ => lab, h.1.on_path hu, fun i d _ => ?_⟩
  have hi := h.2 i d
  exact hi.trans (by linarith only [hη, (abs_le.mp (ly i)).1])

theorem Potential.below_mean (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (ly : ∀ i, |y i - w i| ≤ η)
    (h : G.Admits D.m w (3*η) C x) :
    V s y ≤ (transition G x).mean (fun t => V t y) := by
  let u := fun t => if t ∈ C then y else if G.Statewise t then D.v t else D.m t
  have hu (t) (ht : t ∈ C) : u t = y := by simp [u, ht]
  have lab (t) : G.Label D.m η t (u t) := by
    by_cases ht : t ∈ C
    · rw [hu t ht]
      refine ⟨fun hs => (ha t ht hs).elim, fun _ i => ?_⟩
      have hw := D.box_abs lη (hbox t ht) i
      obtain ⟨hl, hh⟩ := abs_le.mp (ly i)
      have := abs_le.mp hw
      exact ⟨by linarith only [hl, (hbox t ht i).1, hη],
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    constructor
    · intro hs
      simp only [u, ht, hs, ↓reduceIte]
      exact D.solved t hs
    intro hs i
    simp only [u, ht, hs, ↓reduceIte]
    exact ⟨by linarith, by linarith [D.bound t i]⟩
  have drop := hV.drop s x _ _ (h.nearby hη ly hu lab)
  have he (f : S → ℝ) : G.forecast x (fun _ => f) = (transition G x).mean f :=
    (transition_mean _ _).symm
  have loss : 0 ≤ G.forecast x (fun _ t => G.killed t + sq (u t - y)) := by
    apply Law.nonneg
    intro a
    apply Law.nonneg
    intro t
    exact add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)
  apply (le_add_of_nonneg_right (mul_nonneg hV.positive.le loss)).trans
  refine drop.trans ?_
  rw [he (fun t => G.live V t (u t))]
  refine (Law.congr_support _ ?_).le
  intro t ht
  have ht' := h.1 _ ht
  simp [live, ha t ht', hu t ht']

theorem Potential.common_at (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (ly : ∀ i, |y i - w i| ≤ η)
    (conn : G.Communicates D.m w (3*η) C)
    (hs : s ∈ C) (ht : t ∈ C) : V s y = V t y := by
  obtain ⟨r, hr, hm⟩ := C.exists_max_image (fun u => V u y) ⟨s, hs⟩
  have eq (u : S) (p : Relation.ReflTransGen (G.Edge D.m w (3*η) C) r u) :
      V u y = V r y := by
    induction p with
    | refl => rfl
    | @tail a b _ edge ih =>
      obtain ⟨_, x, hx, hp⟩ := edge
      refine (transition G x).at_ceiling (f := fun t => V t y)
        (ih.ge.trans (hV.below_mean ha hbox hη lη ly hx))
        (fun v hv => hm v (hx.1 v hv)) b hp
  exact (eq s (conn r hr s hs)).trans (eq t (conn r hr t ht)).symm

theorem Potential.common (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (conn : G.Communicates D.m w (3*η) C)
    (hs : s ∈ C) (ht : t ∈ C) : V s =ᶠ[𝓝 w] V t := by
  filter_upwards [Metric.ball_mem_nhds w hη] with y hy
  exact hV.common_at ha hbox hη.le lη (fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y w i).trans (Metric.mem_ball.mp hy).le) conn hs ht

#print axioms Potential.common
end UE.Game
