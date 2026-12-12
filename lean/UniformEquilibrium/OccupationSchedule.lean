import UniformEquilibrium.OccupationMenu

/-! A deterministic block construction. At the end of each scheduled
block use the vector of expected cumulative errors as the next scalar
objective. This uses only the initial state, so no additional random
draws or observations are required. -/
noncomputable section
namespace UE.Game.Occupation
open Finset Filter UE.Discounted
open scoped Classical
variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

def energy (u : I → ℝ) : ℝ := ∑ i, u i ^ 2

omit [DecidableEq I] in
theorem energy_step (u v : I → ℝ) :
    energy v = energy u + 2 * dot u (fun i => v i - u i) +
      energy (fun i => v i - u i) := by
  simp only [energy,dot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem energy_bound {u : I → ℝ} {R : ℝ} (h : ∀ i, |u i| ≤ R) :
    energy u ≤ Fintype.card I * R^2 := by
  have hn := sum_le_sum (s := univ) (f := fun i => u i ^ 2) (g := fun _ => R^2)
    (fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self R)))
  simpa only [energy,sum_const,card_univ,nsmul_eq_mul] using hn

namespace Menu
variable (M : Menu G m b ρ D)

theorem val_append (l k : List (S → D)) (s : S) (i : I) :
    |M.val (l ++ k) s i - M.val l s i| ≤ k.length * (2*G.B) := by
  induction l generalizing s with
  | nil => simpa [val] using M.val_bound k s i
  | cons f l ih =>
    rw [List.cons_append,val,val,add_sub_add_left_eq_sub,← Law.sub]
    exact Law.bound _ fun t => ih t

theorem scalar_append (l k : List (S → D)) (u : I → ℝ) {R : ℝ}
    (h : ∀ s ∈ M.C, M.score u k s ≤ R) (s : S) (hs : s ∈ M.C) :
    M.score u (l ++ k) s - M.score u l s ≤ R := by
  induction l generalizing s with
  | nil =>
    have hz : M.score u [] s = 0 := by simp [score,dot,val]
    rw [List.nil_append,hz,sub_zero]
    exact h s hs
  | cons f l ih =>
    rw [List.cons_append,score_cons,score_cons,add_sub_add_left_eq_sub,← Law.sub]
    exact (Law.mono_support _ (fun t ht => ih t (M.closed s hs (f s) t ht))).trans
      ((M.P s (f s)).const R).le

theorem weight_bound (l : List (S → D)) (s t : S) (d : D) :
    |dot (M.val l s) (M.r t d)| ≤ l.length * (Fintype.card I * (2 * G.B)^2) := by
  have hB := G.nonneg
  have cmp (i : I) (_ : i ∈ univ) :
      |M.val l s i * M.r t d i| ≤ l.length * (2 * G.B) * (2 * G.B) := by
    rw [abs_mul]
    exact mul_le_mul (M.val_bound _ _ _) (M.r_bound _ _ _) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum cmp).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [Nonempty D]

theorem blocks :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : S), s ∈ M.C → ∀ n k : ℕ, ∃ l : List (S → D),
      l.length = k*n ∧ energy (M.val l s) ≤
        (k * (n:ℝ)^2 + (k:ℝ)^2 * K * n) * (Fintype.card I * (2*G.B)^2) := by
  obtain ⟨K,hK,hs⟩ := M.uniform_scalar
  let Q : ℝ := Fintype.card I * (2*G.B)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K,hK,?_⟩
  intro s h n k
  induction k with
  | zero => exact ⟨[],by simp,by simp [energy,val]⟩
  | succ k ih =>
    obtain ⟨l,hl,he⟩ := ih
    let u := M.val l s
    let r := M.best u n
    let v := M.val (l ++ r) s
    have hr : r.length = n := M.best_length u n
    have hR : 0 ≤ (l.length : ℝ) * Q := by positivity
    have hu : ∀ t ∈ M.C, M.score u r t ≤ K * (l.length * Q) :=
      hs u _ hR (M.weight_bound l s) n
    have hstep : dot u (fun i => v i - u i) ≤ K * (l.length * Q) := by
      have hh := M.scalar_append l r u hu s h
      simpa only [score,dot,mul_sub,sum_sub_distrib] using hh
    have hsq : energy (fun i => v i - u i) ≤ (n:ℝ)^2 * Q := by
      refine (energy_bound (M.val_append l r s)).trans ?_
      rw [hr]
      dsimp only [Q]
      exact le_of_eq (by ring)
    refine ⟨l ++ r,by rw [List.length_append,hl,hr,Nat.succ_mul],?_⟩
    rw [hl,Nat.cast_mul] at hstep
    change energy v ≤ (_ + _) * Q
    change energy u ≤ (_ + _) * Q at he
    rw [energy_step u v,Nat.cast_succ]
    have hn : 0 ≤ K * n * Q := by positivity
    linarith only [he,hstep,hsq,hn]

theorem schedule (hρ : 0 < ρ) :
    ∃ H : ℕ, 0 < H ∧ ∀ s ∈ M.C, ∃ l : List (S → D), l.length = H ∧
      ∀ i, |M.val l s i| ≤ H * ρ := by
  obtain ⟨K,hK,h⟩ := M.blocks
  let Q : ℝ := Fintype.card I * (2*G.B)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+K)*Q / ρ^2)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  refine ⟨n*n,by positivity,?_⟩
  intro s hs
  obtain ⟨l,hl,he⟩ := h s hs n n
  refine ⟨l,hl,fun i => ?_⟩
  have hsq : (M.val l s i)^2 ≤ energy (M.val l s) :=
    single_le_sum (f := fun j => (M.val l s j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hk := (div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hn
  have big := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ (n:ℝ)^3 by positivity)
  change _ ≤ _ * Q at he
  rw [Nat.cast_mul]
  have hbound : (M.val l s i)^2 ≤ ((n:ℝ)*n*ρ)^2 := by linarith only [he,hsq,big]
  exact (sq_le_sq.mp hbound).trans_eq (abs_of_pos (by positivity))

#print axioms schedule
end Menu
end UE.Game.Occupation
