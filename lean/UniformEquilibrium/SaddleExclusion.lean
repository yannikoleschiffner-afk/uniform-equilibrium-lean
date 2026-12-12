import UniformEquilibrium.SafeActions

/-! A signed-game boundary argument. At a lower face the only action
that can attain the one-stage minmax in a nearby product is the player's
unique safe action. This gives the sign of the departing distribution,
without any sign assumption on the actual rewards. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem floor_direction (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    (i : I) (hw : w i = D.lo η s i) (different : J ≠ {i}) :
    0 ≤ ρ.mean (offset w u i) := by
  have hi : e i = 0 := down.tangent i fun mem => (Morse.mem_free.mp mem).1.ne hw.symm
  have unchanged := B.nonsingleton_unchanged hs hx stay down ex hi different
  obtain ⟨d,hd,hstrict⟩ := B.stay_pure hs hx stay down hi
  have val : w i + η = D.m s i := by rw [hw, Data.lo, sub_add_cancel]
  have near : ∀ᶠ n in atTop, ∀ z, z ≠ d →
      G.ordinary s D.m (tremble x a J n) i z < D.m s i := by
    refine eventually_all.mpr fun z => ?_
    by_cases hz : z = d
    · exact Eventually.of_forall fun _ h => (h hz).elim
    have lim := ((continuous_play_mean i
      (fun a : Joint A s => (G.move s a).mean (fun t => D.m t i)) z).tendsto x).comp
      (tremble_limit x a J)
    filter_upwards [lim.eventually (gt_mem_nhds ((hstrict z hz).trans_eq val))] with n hn _
    exact hn
  obtain ⟨n, sn⟩ := near.exists
  let y := tremble x a J n
  obtain ⟨z, hz⟩ := (D.recur s i).2 y
  have re : z = d := by_contra fun he => (sn z he).not_ge hz
  subst z
  have hm : D.m s i ≤ (transition G y).mean (fun t => D.m t i) := by
    have eq : y i = Discounted.pure d := by simp [y, tremble, unchanged, hd]
    rw [transition_mean, disintegrate i, eq, pure_mean]
    exact hz
  have same (t : S) (ht : t ∈ C) : D.m t i = D.m s i := by
    have eq := hw.symm.trans (B.shared_floor hs i hw t ht)
    unfold Data.lo at eq
    linarith
  have av := (ex.scale n).average (f := fun t => D.m t i) same
  have hp := ex.positive
  have pq : 0 < (1/((n:ℝ)+1))^J.card * q := by positivity
  have lower : 0 ≤ ρ.mean (fun t => D.m t i - D.m s i) := by
    rw [av] at hm
    exact nonneg_of_mul_nonneg_right (by linarith only [hm]) pq
  refine lower.trans (ρ.mono fun t => ?_)
  unfold offset
  linarith only [val, ((B.inputs.box B.land.small.1.le t) i).1]

/-- Every indifferent unilateral exit and every minimal simultaneous
exit would give a feasible direction of strictly negative derivative. -/
theorem exclusion (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    (neutral : ∀ i, J = {i} → ρ.mean (offset w u i) = 0) : False := by
  apply (B.sign hs hx stay ex neutral).not_ge
  apply down.stat
  intro i
  constructor
  · intro hw
    by_cases eq : J = {i}
    · exact (neutral i eq).ge
    exact B.floor_direction hs hx stay down ex i hw eq
  intro hw
  refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
  intro t
  change u t i - w i ≤ 0
  rw [hw]
  exact sub_nonpos.mpr (((B.inputs.box B.land.small.1.le t) i).2)

theorem no_joint_exit (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ) (size : 1 < J.card) : False := by
  refine B.exclusion hs hx stay down ex fun i eq => ?_
  simp [eq] at size

#print axioms exclusion
end Block
end UE.Game
