import UniformEquilibrium.OccupationSchedule

/-! Reset a finite schedule at successive cycle boundaries. Public memory
is a list of the remaining state-dependent action tables. The empty list
asks the current state to select the next schedule. -/
noncomputable section
namespace UE.Game.Occupation
open Finset Filter UE.Discounted
open scoped Classical
variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

theorem transition_pos {s : S} {x : Mix A s} (a : Joint A s)
    (ha : 0 < (joint x).mass a) (t : S) (ht : 0 < (G.move s a).mass t) :
    0 < (transition G x).mass t :=
  lt_of_lt_of_le (mul_pos ha ht)
    (single_le_sum (f := fun z => (joint x).mass z * (G.move s z).mass t)
      (fun z _ => mul_nonneg ((joint x).pos _) ((G.move s z).pos _)) (mem_univ a))

namespace Menu
variable (M : Menu G m b ρ D)

theorem shift (f : S → D) (l : List (S → D)) (s : S) (i : I) (y : ℝ) :
    (joint (M.x s (f s))).mean (fun a => G.reward s a i +
      (G.move s a).mean (fun t => M.val l t i + y)) =
    M.val (f :: l) s i + b i + y := by
  simp only [Law.add,Law.const,val,r,P,transition_mean]
  ring

variable [Nonempty D]

theorem cycle (hρ : 0 < ρ) : ∃ P : Plan G m b ρ, ∀ s ∈ M.C, ∃ q, P.valid q s := by
  obtain ⟨H,hH,h⟩ := M.schedule hρ
  let Q := {l : List (S → D) // l.length ≤ H}
  let empty : Q := ⟨[], Nat.zero_le _⟩
  have scripts (s : S) : ∃ q : Q, s ∈ M.C →
      q.val.length = H ∧ ∀ i, |M.val q.val s i| ≤ H * ρ := by
    by_cases hs : s ∈ M.C
    · obtain ⟨l,hl,hb⟩ := h s hs
      exact ⟨⟨l,hl.le⟩,fun _ => ⟨hl,hb⟩⟩
    exact ⟨empty,fun e => (hs e).elim⟩
  choose start hs using scripts
  let run (q : Q) (s : S) : Q := if q.val = [] then start s else q
  let rest (q : Q) (s : S) : Q :=
    ⟨(run q s).val.tail, by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (run q s).property⟩
  let head (q : Q) (s : S) : S → D :=
    (run q s).val.headD (fun _ => Classical.choice ‹Nonempty D›)
  have split (q : Q) (s : S) (hc : s ∈ M.C) :
      (run q s).val = head q s :: (rest q s).val := by
    have ne : (run q s).val ≠ [] := by
      unfold run
      split
      · intro hz
        have hn := (hs s hc).1
        rw [hz,List.length_nil] at hn
        exact hH.ne hn
      · assumption
    dsimp only [head,rest]
    cases he : (run q s).val with
    | nil => exact (ne he).elim
    | cons => rfl
  let K := H * (2 * G.B + ρ)
  have hb (q : Q) (s : S) (i : I) {y : ℝ} (hy : |y| = ρ) :
      |M.val q.val s i + q.val.length * y| ≤ K := by
    have hB := G.nonneg
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.val.length),hy]
    refine (add_le_add (M.val_bound _ _ _) le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.property) (by positivity)
  have hB := G.nonneg
  let out : Plan G m b ρ := {
    Q := Q
    valid := fun _ s => s ∈ M.C
    mix := fun q s => M.x s (head q s s)
    step := fun q s _ => rest q s
    hi := fun q s i => M.val q.val s i + q.val.length * (-ρ)
    lo := fun q s i => M.val q.val s i + q.val.length * ρ
    K := K
    nonneg := by dsimp [K]; positivity
    upper := fun q s i => hb q s i (by rw [abs_neg,abs_of_pos hρ])
    lower := fun q s i => hb q s i (abs_of_pos hρ)
    stay := fun q s hc a ha t ht => M.closed s hc _ t (transition_pos a ha t ht)
    floor := fun _ s hc => M.floor s hc
    safe := fun q s hc => M.safe s hc _
    drift_hi := by
      intro q s hc i
      rw [M.shift (head q s) (rest q s).val s i ((rest q s).val.length * (-ρ)),
        ← split q s hc]
      have len := congrArg List.length (split q s hc)
      rw [List.length_cons] at len
      have eq : ((run q s).val.length : ℝ) = (rest q s).val.length + 1 := by exact_mod_cast len
      have le : M.val (run q s).val s i + (run q s).val.length * (-ρ) ≤
          M.val q.val s i + q.val.length * (-ρ) := by
        unfold run
        split
        · next hz =>
          rw [hz,List.length_nil,Nat.cast_zero,val,(hs s hc).1]
          linarith only [(abs_le.mp ((hs s hc).2 i)).2]
        exact le_rfl
      rw [eq] at le
      linarith only [le]
    drift_lo := by
      intro q s hc i
      rw [M.shift (head q s) (rest q s).val s i ((rest q s).val.length * ρ),
        ← split q s hc]
      have len := congrArg List.length (split q s hc)
      rw [List.length_cons] at len
      have eq : ((run q s).val.length : ℝ) = (rest q s).val.length + 1 := by exact_mod_cast len
      have le : M.val q.val s i + q.val.length * ρ ≤
          M.val (run q s).val s i + (run q s).val.length * ρ := by
        unfold run
        split
        · next hz =>
          rw [hz,List.length_nil,Nat.cast_zero,val,(hs s hc).1]
          linarith only [(abs_le.mp ((hs s hc).2 i)).1]
        exact le_rfl
      rw [eq] at le
      linarith only [le]
  }
  exact ⟨out,fun s hc => ⟨empty,hc⟩⟩

#print axioms cycle
end Menu

/-- A finite communicating menu may depend on the target accuracy. -/
theorem menu_statewise (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (s : S)
    (hcap : G.Cap m)
    (hm : ∀ ρ : ℝ, 0 < ρ → ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
      (M : Menu G m b ρ D), s ∈ M.C) :
    G.Statewise s := by
  obtain ⟨D,fd,nd,M,_⟩ := hm 1 one_pos
  refine G.occupation_statewise m b s hcap M.bound ?_
  intro ρ hp
  obtain ⟨T,ft,nt,Q,hq⟩ := hm ρ hp
  obtain ⟨P,hP⟩ := Q.cycle hp
  exact ⟨P,hP s hq⟩
#print axioms menu_statewise
end UE.Game.Occupation
