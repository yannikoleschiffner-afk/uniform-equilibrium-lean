import UniformEquilibrium.TopGuardianWeak
import UniformEquilibrium.Allocation

/-! An indifferent exterior change would produce a feasible direction
with negative derivative and zero owner component. The exclusion holds
at stationary points and at first contacts, including simultaneous ones. -/
noncomputable section
namespace UE.Game.Guardian
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Game.Top UE.Index UE.Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b r : ℝ} {α w : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}
variable {i : I} {d : A s i} {q : ℝ} {ρ : Law S}

theorem excess_mean (h : G.Exit C (Function.update x i (Discounted.pure d)) q ρ)
    (w : I → ℝ) (u : S → I → ℝ) :
    excess G C w u x i d = q * ρ.mean (offset w u i) := by
  rw [← h.mean]
  unfold excess
  rw [transition_mean]
  rfl

theorem protected_face (ex : G.Exit C (Function.update x i (Discounted.pure d)) q ρ)
    (hq : 0 < q) (he : 0 < η) (hu : D.Inputs η u)
    (hbox : ∀ t ∈ C, ∀ j, D.m t j ≤ ceiling α η j)
    (j : I) (hw : w j = α j)
    (prot : 0 ≤ (play i x d).mean (reference G D.m (ceiling α η) s j)) :
    0 ≤ ρ.mean (offset w u j) := by
  unfold reference play at prot
  rw [Law.sub,Law.const,← transition_mean] at prot
  let p := transition G (Function.update x i (Discounted.pure d))
  apply nonneg_of_mul_nonneg_right _ hq
  rw [← ex.mean,forecast,← transition_mean]
  have low : 0 ≤ p.mean (fun t => D.m t j - ceiling α η j) := by
    rw [Law.sub,Law.const]
    exact prot
  refine low.trans (p.mono ?_)
  intro t
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht]
    exact sub_nonpos.mpr (hbox t ht j)
  rw [ite_eq_right ht,offset,hw,ceiling]
  linarith only [((hu.box he.le t) j).1]

variable [∀ s i, Nonempty (A s i)]
namespace Network
variable (N : Network G C J)
include N

theorem excludes_at (R : Region D η b V C α) (hs : s ∈ C) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (ho : Outside G D.m (ceiling α η) s M x)
    (hd : d ∉ M i) (hl : α ≤ w) (hh : w ≤ G.high s) (hu : D.Inputs η u)
    (low : ∀ t ∉ C, G.live V t (u t) < V s w)
    (sign : ∀ z, Morse.Feasible (D.lo η s) (G.high s) w z →
      z i = 0 → 0 ≤ fderiv ℝ (V s) w z) :
    excess G C w u x i d ≠ 0 := by
  intro eq
  have box (t) (ht : t ∈ C) (j : I) : D.m t j ≤ ceiling α η j :=
    sub_le_iff_le_add.mp (R.box t ht j).1
  have T : Contact G D.m (ceiling α η) C s M :=
    ⟨box,N.unique s hs M hM,fun _ ha _ ht => N.stay hs hM ha ht,x,hx.1,ho⟩
  have stay := T.stays hx.1
  obtain ⟨a,q,ρ,he,ex⟩ := N.minimal hs hM hx.1 stay i d hd
  have exit := ex.exit
  rw [force_one,he] at exit
  rw [excess_mean exit] at eq
  have neutral := (mul_eq_zero.mp eq).resolve_left ex.positive.ne'
  have neutral' (j : I) (hj : ({i} : Finset I) = {j}) : ρ.mean (offset w u j) = 0 :=
    (singleton_inj.mp hj) ▸ neutral
  have land := R.land
  have he' := land.small.1
  have safe : G.Admits D.m w (3*η) C x := by
    refine ⟨stay,fun j z => (T.scores hx.1 ho j z).trans ?_⟩
    unfold ceiling
    linarith only [hl j,he']
  have W := R.at_label hl hh
  have neg := ex.negative land.potential N.active W.box he' land.small.2.le hu
    W.comm hs safe neutral' low
  let z := fun j => ρ.mean (offset w u j)
  have feas : Morse.Feasible (D.lo η s) (G.high s) w z := by
    intro j
    constructor
    · intro hw
      by_cases hj : j = i
      · subst j
        exact neutral.ge
      have ha := (hl j).antisymm (hw.trans_le (R.box s hs j).1)
      have ht : D.m s j = ceiling α η j := by
        rw [ceiling,ha,hw,Data.lo,sub_add_cancel]
      have hp := hx.protect (D.floors.converges D.caps) T ho ht i (Ne.symm hj) d
      exact protected_face exit ex.positive he' hu box _ ha.symm hp
    intro hw
    refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
    intro t
    rw [offset,hw]
    exact sub_nonpos.mpr (((hu.box he'.le t) j).2)
  have hp := sign z feas neutral
  rw [Morse.expand] at hp
  exact neg.not_ge hp

/-- At the coordinate minimum, equality cannot hold if no point of the
strict component has yet attained that coordinate. -/
theorem first_contact (R : Region D η b V C α) (tu : D.Tuple η V r U)
    (hs : s ∈ C) (hM : M ∈ J s) (hm : Minima (U s) α)
    (hx : Allowed G D.m (ceiling α η) s M x) (ho : Outside G D.m (ceiling α η) s M x)
    (hd : d ∉ M i) (hi : ∀ z ∈ U s, α i < z i) (hu : Exterior D η U C u) :
    excess G C α u x i d ≠ 0 := by
  obtain ⟨w,hw,hwi⟩ := hm.attain i
  have P := R.land.potential
  have hv := P.smooth s
  have part := (tu s).2 (N.active s hs)
  have contact (z) (hz : z ∈ U s) : w i < z i := hwi.trans_lt (hi _ hz)
  have hh := contact_height hv.continuous part hw contact
  have upper := (part_closure_subset hv.continuous part hw).1.2
  have W := R.at_label (hm.lower w hw) upper
  let v (t : S) := if t ∈ C then w else u t
  have hv' : D.Inputs η v := by
    intro t
    by_cases ht : t ∈ C
    · simp only [v,ht,↓reduceIte]
      exact ⟨fun h => (N.active _ ht h).elim,fun _ => W.box t ht⟩
    simp only [v,ht,↓reduceIte]
    exact ⟨(hu _ ht).1,fun h => interior_subset ((hu t ht).2 h).2⟩
  have low (t : S) (ht : t ∉ C) : G.live V t (v t) < V s w := by
    by_cases solved : G.Statewise t
    · rw [live,ite_eq_left solved]
      exact P.pos s (N.active s hs) w
    rw [live,ite_eq_right solved,hh,show v t = u t from ite_eq_right ht]
    exact (part_subset ((tu _).2 solved) ((hu _ ht).2 solved).1).2
  have ne := N.excludes_at R hs hM hx ho hd (hm.lower w hw) upper hv' low
    (fun _ hf hz => contact_deriv hv part hw contact hf hz.le)
  have eq : excess G C w v x i d = excess G C α u x i d := by
    unfold excess
    refine Law.congr_support _ fun t _ => ?_
    by_cases ht : t ∈ C <;> simp [v,ht,hwi]
  exact eq ▸ ne

#print axioms excludes_at
#print axioms first_contact
end Network
end UE.Game.Guardian
