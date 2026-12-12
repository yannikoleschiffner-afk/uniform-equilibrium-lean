import UniformEquilibrium.SaddleExclusion
import UniformEquilibrium.TopCoalition
import UniformEquilibrium.IndexRectangle

/-! No unilateral indifference on exit. The whole best-response
rectangle stays inside the block, including simultaneous changes
to actions outside the original supports. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

theorem exit_of_not_stays (h : ¬ G.Stays C x) : ∃ q ρ, 0 < q ∧ G.Exit C x q ρ := by
  have hp : 0 < Top.hazard G C x := by
    unfold Stays at h
    push Not at h
    obtain ⟨t, ht, out⟩ := h
    have le := single_le_sum (f := fun v => (transition G x).mass v * Top.outside C v)
      (fun v _ => mul_nonneg ((transition G x).pos v) (show 0 ≤ Top.outside C v by
        unfold Top.outside; split <;> norm_num)) (mem_univ t)
    exact lt_of_lt_of_le (by simpa [Top.outside, out] using ht) le
  obtain ⟨π, hπ⟩ := Top.conditioned x hp
  exact ⟨_, π, hp, hπ⟩

theorem Stays.force_empty (h : G.Stays C x) (a : Joint A s) : G.Stays C (force x a ∅) := by
  have eq : force x a ∅ = x := by funext j; simp [force]
  exact eq.symm ▸ h

theorem Stays.minimal (h : G.Stays C x) (hJ : ¬ G.Stays C (force x a J)) :
    ∃ K ⊆ J, ∃ q ρ, G.MinimalExit C x a K q ρ := by
  let L := J.powerset.filter fun K => ¬ G.Stays C (force x a K)
  have he : J ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hJ⟩
  obtain ⟨K,hK,hm⟩ := exists_min_image L card ⟨J, he⟩
  obtain ⟨hk, out⟩ := mem_filter.mp hK
  have sub := mem_powerset.mp hk
  obtain ⟨q, π, pq, ex⟩ := exit_of_not_stays out
  have ne : K.Nonempty := nonempty_iff_ne_empty.mpr fun eq => out (eq.symm ▸ h.force_empty a)
  refine ⟨K, sub, q, π, ne, pq, ex, ?_⟩
  intro M ht
  by_contra he'
  have mem : M ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sub), he'⟩
  exact (card_lt_card ht).not_ge (hm M mem)

def allowed (G : Game A) (H : Finset S) (x : Mix A s) (i : I) : Finset (A s i) :=
  univ.filter fun d => G.Stays H (Function.update x i (Discounted.pure d))

theorem mem_allowed (i : I) (d : A s i) :
    d ∈ G.allowed H x i ↔ G.Stays H (Function.update x i (Discounted.pure d)) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Stays.allowed (stay : G.Stays H x) : x ∈ rectangle (G.allowed H x) := by
  intro i d hd
  refine (mem_allowed _ _).mpr ?_
  intro t ht
  by_contra hn
  have hz := stay.zero_entry i d hd t
  simp only [kernel, hn, ↓reduceIte] at hz
  exact ht.ne' hz

theorem Stays.constant (stay : G.Stays H x) (hu : ∀ t ∈ H, u t = w) :
    G.output u x = w := by
  funext i
  exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
    (fun t ht => by rw [hu t (stay t ht)])).trans ((transition G x).const _)

theorem score_eq (hu : ∀ t ∈ H, u t = w) {i : I} {d : A s i}
    (h : d ∈ G.allowed H x i) : G.ordinary s u x i d = w i := by
  rw [ordinary, ← response_mean]
  exact congrFun (((mem_allowed i d).mp h).constant hu) i

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem best_stays (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} {d : A s i}
    (best : ∀ z, G.ordinary s u x i z ≤ G.ordinary s u x i d) :
    G.Stays C (Function.update x i (Discounted.pure d)) := by
  obtain ⟨z, pz⟩ := (x i).some_mass
  have vw := score_eq B.fixed (stay.allowed i z pz)
  have hd : G.ordinary s u x i d = w i :=
    le_antisymm ((hx i z pz d).trans_eq vw) (vw.ge.trans (best z))
  by_contra out
  obtain ⟨p,π,hp,ex⟩ := exit_of_not_stays out
  obtain ⟨a₀,_⟩ := (joint x).some_mass
  let a := Function.update a₀ i d
  have eq : force x a {i} = Function.update x i (Discounted.pure d) := by
    rw [force_one, show a i = d from Function.update_self _ _ _]
  have h : G.MinimalExit C x a {i} p π := by
    refine ⟨singleton_nonempty _, hp, by rwa [eq], fun K hk => ?_⟩
    rw [show K = ∅ from card_eq_zero.mp (by simpa using card_lt_card hk)]
    exact (B.safe hs hx stay).1.force_empty a
  apply B.exclusion hs hx stay down h
  intro j hj
  have ej := singleton_inj.mp hj
  subst j
  have av := ex.average (f := fun t => u t i) (k := w i)
    (fun t ht => by rw [B.fixed t (B.sub ht)])
  rw [ordinary, ← response_mean] at hd
  have zero : p * π.mean (offset w u i) = 0 := by
    change (G.response x i d).mean (fun t => u t i) = w i + p * π.mean (offset w u i) at av
    linarith only [av, hd]
  exact (mul_eq_zero.mp zero).resolve_left hp.ne'

theorem best_set (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (i : I) (d : A s i) :
    d ∈ G.allowed H x i ↔ ∀ z, G.ordinary s u x i z ≤ G.ordinary s u x i d := by
  refine ⟨fun hd z => ?_, fun h => (mem_allowed i d).mpr
    ((B.best_stays hs hx stay down h).mono B.sub)⟩
  rw [score_eq B.fixed hd]
  exact (G.no_improvement hx i z).trans_eq (congrFun (stay.constant B.fixed) i)

theorem corners (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (a : Joint A s) (ha : ∀ i, a i ∈ G.allowed H x i)
    (t : S) (ht : 0 < (G.move s a).mass t) : t ∈ C := by
  have st := (B.safe hs hx stay).1
  by_contra nt
  have dep : ¬ G.Stays C (force x a univ) := by
    intro hz
    refine nt (hz t (reachable ?_ ht))
    exact prod_pos fun i _ => by simp [force, Discounted.pure]
  obtain ⟨J, _, q, π, ex⟩ := st.minimal dep
  refine B.exclusion hs hx stay down ex ?_
  intro i hi
  subst J
  have law := ex.exit
  rw [force_one] at law
  have safe := B.best_stays hs hx stay down ((B.best_set hs hx stay down i _).mp (ha i))
  obtain ⟨v,pv⟩ := π.some_mass
  exact False.elim ((mul_pos ex.positive pv).ne ((safe.zero_exit v).symm.trans (law v)))

#print axioms corners
end Block
end UE.Game
