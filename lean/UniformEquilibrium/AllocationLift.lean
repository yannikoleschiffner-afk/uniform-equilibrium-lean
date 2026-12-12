import UniformEquilibrium.AllocationLiftControl

/-! Common lift of both arriving obstruction types. A weak comparison
at the witness extends across the connected tuple, then to the
reference point in its closure. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} 
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {C : Finset S} {Y : S → Set (I → ℝ)} {x : Mix A s}
variable {α : I → ℝ} {i j : I} {d : A s i}
open Guardian

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem no_indifference (h : Completion D η V a U H W Y) (ch : C ⊆ H)
    (reg : Region D η c V C w) (hs : s ∈ C)
    (safe : G.Admits D.m α η C x) (le : α ≤ w)
    (out : ¬ G.Stays C (Function.update x i (Discounted.pure d))) (hv : ∀ t, v t ∈ Y t)
    (protect : ∀ j, i ≠ j → w j = D.lo η s j → ∀ (p : ℝ) (ρ : Law S), 0 < p →
      G.Exit C (Function.update x i (Discounted.pure d)) p ρ → 0 ≤ ρ.mean (offset w v j)) :
    excess G C w v x i d ≠ 0 := by
  intro eq
  obtain ⟨z,_⟩ := (joint x).some_mass
  let f := Function.update z i d
  have he : f i = d := Function.update_self _ _ _
  have outside : ¬ G.Stays C (force x f {i}) := by rwa [force_one,he]
  obtain ⟨K,hK,p,ρ,ex⟩ := safe.1.minimal outside
  have hk : K = {i} := Finset.eq_of_subset_of_card_le hK
    (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ex.active)
  subst K
  have exit := ex.exit
  rw [force_one,he] at exit
  rw [excess_mean exit] at eq
  have neutral := (mul_eq_zero.mp eq).resolve_left ex.positive.ne'
  have neutral' (j : I) (hj : ({i} : Finset I) = {j}) : ρ.mean (offset w v j) = 0 :=
    (Finset.singleton_inj.mp hj) ▸ neutral
  have low (t : S) (_ : t ∉ C) : G.live V t (v t) < V s w := by
    rw [F.level s (ch hs)]
    by_cases solved : G.Statewise t
    · rw [live,ite_eq_left solved]
      exact F.height
    rw [live,ite_eq_right solved]
    exact (part_subset ((h.tuple t).2 solved) (hv t)).2
  have hu := h.tuple.inputs hv
  have safe' : G.Admits D.m w (3*η) C x :=
    ⟨safe.1,fun j b => (safe.2 j b).trans (by linarith only [le j,F.land.small.1])⟩
  have neg := ex.negative F.land.potential reg.unsolved reg.box F.land.small.1 F.land.small.2.le hu
    reg.comm hs safe' neutral' low
  let y := fun j => ρ.mean (offset w v j)
  have feas : Morse.Feasible (D.lo η s) (G.high s) w y := by
    intro j
    constructor
    · intro hw
      by_cases hj : i = j
      · subst j; exact neutral.ge
      exact protect j hj hw p ρ ex.positive exit
    intro hw
    refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
    intro t
    rw [offset,hw]
    exact sub_nonpos.mpr (((hu.box F.land.small.1.le t) j).2)
  have hp := F.stat s (ch hs) _ feas
  rw [Morse.expand] at hp
  exact neg.not_ge hp

theorem lift (h : Completion D η V a U H W Y) (ch : C ⊆ H)
    (reg : Region D η c V C α) (mins : ∀ t ∈ C, Morse.Minima (Y t) α) (hs : s ∈ C)
    (hx : G.Admits D.m α η C x)
    (weak : ∀ i d, ¬ G.Stays C (Function.update x i (Discounted.pure d)) →
      ∃ v, (∀ t ∉ C, v t ∈ Y t) ∧ excess G C α v x i d ≤ 0)
    (strict : ∀ j, w j = D.lo η s j → ∀ d, ¬ G.Stays C (Function.update x j (Discounted.pure d)) →
      G.ordinary s D.m x j d < D.m s j) : x ∈ eqSet (G.ordinary s u) := by
  have le := (mins s hs).lower w (F.approach h (ch hs))
  have top := reg.at_label le (show w ≤ G.high s from fun i => (F.box (ch hs) i).2)
  obtain ⟨e,down⟩ := F.downslope h (ch hs)
  rw [eqSet_iff]
  intro i d
  have val : G.output u x i = w i :=
    ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [F.fixed t (ch (hx.1 t ht))])).trans ((transition G x).const _)
  rw [← output_mean,val,← sub_nonpos]
  have eq : G.ordinary s u x i d - w i = excess G C w u x i d := by
    rw [ordinary,← response_mean]
    calc
      _ = (G.response x i d).mean (fun t => u t i - w i) := by rw [Law.sub,Law.const]
      _ = _ := by
        apply Law.congr_support
        intro t _
        by_cases ht : t ∈ C
        · rw [ite_eq_left ht,F.fixed t (ch ht),sub_self]
        rw [ite_eq_right ht]
  rw [eq]
  by_cases st : G.Stays C (Function.update x i (Discounted.pure d))
  · exact (Nested.zero_off (fun t ht => ite_eq_left ht) st).le
  obtain ⟨v,hv,hv'⟩ := weak _ _ st
  let z (t : S) := if t ∈ C then h.tuple.pick t else v t
  have hz : z ∈ Set.univ.pi Y := by
    intro t _
    unfold z
    split
    · exact h.tuple.pick_mem _
    exact hv _ ‹_›
  have hz' : excess G C w z x i d ≤ 0 := by
    refine le_trans (Law.mono _ ?_) hv'
    intro t
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht,ite_eq_left ht]
    rw [ite_eq_right ht,ite_eq_right ht,show z t = v t from ite_eq_right ht]
    exact sub_le_sub_left (le i) _
  have hc : Continuous (fun v => excess G C w v x i d) := by
    unfold excess Law.mean
    apply continuous_finsetSum
    intro t _
    by_cases ht : t ∈ C
    · simp [ht]
      exact continuous_const
    simp only [ht,↓reduceIte]
    fun_prop
  by_contra! hpos
  obtain ⟨r,hr,_,hr'⟩ := h.near F (z := u) (fun t ht => .inl (F.fixed t ht)) (fun _ _ => rfl)
    (hc.continuousAt.eventually (lt_mem_nhds hpos))
  obtain ⟨p,hp,hp'⟩ := h.tuple.preconnected.intermediate_value hz
    (show r ∈ Set.univ.pi Y from fun t _ => hr' t) hc.continuousOn
    (show 0 ∈ Set.Icc (excess G C w z x i d) (excess G C w r x i d) from ⟨hz',le_of_lt hr⟩)
  have hp'' (t) := hp t (Set.mem_univ _)
  refine F.no_indifference h ch top hs hx le st hp'' ?_ hp'
  intro j hj hw p' ρ ppos ex
  exact protected_face ex ppos F.land.small.1 (h.tuple.inputs hp'')
    (fun t ht k => sub_le_iff_le_add.mp (top.box t ht k).1) j rfl
    (top.face_protected hs hx le down hw (strict j hw) hj d)

#print axioms lift
end Phase
end UE.Game
