import UniformEquilibrium.OccupationPayoff

/-! Scheduling an invariant occupation without shared randomization.
We minimize scalar cumulative excesses over finite deterministic lists of
state-dependent prescriptions. Communication bounds the difference of the
optimal scalar excesses at any two starting states independently of time. -/
noncomputable section
namespace UE.Game.Occupation
open Finset Filter UE.Discounted
open scoped Classical
variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

def transition (G : Game A) {s : S} (x : Mix A s) : Law S where
  mass t := (joint x).mean fun a => (G.move s a).mass t
  pos t := Law.nonneg _ fun a => (G.move s a).pos t
  total := by rw [Law.sum]; simp only [Law.total, Law.const]

theorem transition_mean {s : S} (x : Mix A s) (f : S → ℝ) :
    (transition G x).mean f = (joint x).mean fun a => (G.move s a).mean f := by
  simp only [Law.mean,transition,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [mul_sum]

def Link (G : Game A) (C : Finset S) (x : ∀ s, D → Mix A s) (s t : S) : Prop :=
  s ∈ C ∧ t ∈ C ∧ ∃ d, 0 < (transition G (x s d)).mass t

/-- All menu entries are independent products. Entries receiving zero
occupation mass may be used for communication. -/
structure Menu (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (ρ : ℝ)
    (D : Type) [Fintype D] where
  C : Finset S
  x : ∀ s, D → Mix A s
  floor : ∀ s ∈ C, ∀ i, m s i ≤ b i
  safe : ∀ s ∈ C, ∀ k i d, (play i (x s k) d).mean
    (fun a => (G.move s a).mean fun t => m t i) ≤ b i + ρ
  closed : ∀ s ∈ C, ∀ d t, 0 < (transition G (x s d)).mass t → t ∈ C
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Link G C x) s t
  μ : Law (S × D)
  support : ∀ p, 0 < μ.mass p → p.1 ∈ C
  invariant : ∀ f : S → ℝ,
    μ.mean (fun p => (transition G (x p.1 p.2)).mean f) = μ.mean (fun p => f p.1)
  reward : ∀ i, μ.mean (fun p => (joint (x p.1 p.2)).mean
    (fun a => G.reward p.1 a i)) = b i

def dot (u v : I → ℝ) : ℝ := ∑ i, u i * v i

omit [DecidableEq I] in
theorem dot_mean {T : Type} [Fintype T] (p : Law T) (u : I → ℝ) (f : T → I → ℝ) :
    dot u (fun i => p.mean (fun t => f t i)) = p.mean (fun t => dot u (f t)) := by
  simp only [dot, ← Law.smul, Law.sum]

namespace Menu
variable (M : Menu G m b ρ D)

def P (s : S) (d : D) : Law S := transition G (M.x s d)

def r (s : S) (d : D) (i : I) := (joint (M.x s d)).mean (fun a => G.reward s a i) - b i

include M in
theorem bound (i : I) : |b i| ≤ G.B := by
  rw [← M.reward i]
  exact Law.bound _ fun p => Law.bound _ fun a => G.bounded _ a i

theorem r_bound (s : S) (d : D) (i : I) : |M.r s d i| ≤ 2*G.B := by
  rw [r,two_mul]
  exact (abs_sub _ _).trans (add_le_add (Law.bound _ fun a => G.bounded _ a i) (M.bound i))

theorem dot_zero (u : I → ℝ) : M.μ.mean (fun p => dot u (M.r p.1 p.2)) = 0 := by
  rw [← dot_mean M.μ u (fun p => M.r p.1 p.2)]
  simp only [dot, r, Law.sub, M.reward, Law.const,sub_self,mul_zero,sum_const_zero]

/-- At each date a deterministic table chooses a menu entry at each state. -/
def val : List (S → D) → S → I → ℝ
  | [], _, _ => 0
  | f :: l, s, i => M.r s (f s) i + (M.P s (f s)).mean (fun t => val l t i)

theorem val_bound (l : List (S → D)) (s : S) (i : I) :
    |M.val l s i| ≤ l.length * (2*G.B) := by
  induction l generalizing s with
  | nil => simp [val]
  | cons f l ih =>
    rw [val,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (2*G.B))]
    exact (abs_add_le _ _).trans (add_le_add (M.r_bound _ _ _) (Law.bound _ fun t => ih t))

def score (u : I → ℝ) (l : List (S → D)) (s : S) := dot u (M.val l s)

theorem score_cons (u : I → ℝ) (l : List (S → D)) (f : S → D) (s : S) :
    M.score u (f :: l) s = dot u (M.r s (f s)) +
      (M.P s (f s)).mean (M.score u l) := by
  unfold score dot
  simp only [val,mul_add,sum_add_distrib,← Law.smul,Law.sum]

theorem path {s t : S} (h : Relation.ReflTransGen (Link G M.C M.x) s t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : S → ℝ) (R : ℝ), 0 ≤ R →
      (∀ u ∈ M.C, v u ≤ v s) →
      (∀ u ∈ M.C, ∀ d, v u ≤ (M.P u d).mean v + R) →
      v s - v t ≤ K * R := by
  induction h with
  | refl => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | @tail x y h e ih =>
    obtain ⟨K,hK,hh⟩ := ih
    obtain ⟨hx,hy,d,hd⟩ := e
    let p := M.P x d
    change 0 < p.mass y at hd
    refine ⟨(K+1) / p.mass y, by positivity, ?_⟩
    intro v R hR hm hb
    have hu := hh v R hR hm hb
    have hn (z : S) (_ : z ∈ univ) : 0 ≤ p.mass z * (v s - v z) := by
      rcases (p.pos z).eq_or_lt with hz | hp
      · rw [← hz,zero_mul]
      exact mul_nonneg hp.le (sub_nonneg.mpr (hm z (M.closed x hx d z hp)))
    have hh' : p.mass y * (v s - v y) ≤ p.mean (fun z => v s - v z) :=
      single_le_sum hn (mem_univ y)
    rw [Law.sub,Law.const] at hh'
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have hb' : v x ≤ p.mean v + R := hb x hx d
    linarith only [hu,hh',hb']

theorem span : ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : S), s ∈ M.C →
    ∀ (v : S → ℝ) (R : ℝ), 0 ≤ R →
    (∀ u ∈ M.C, ∀ d, v u ≤ (M.P u d).mean v + R) →
    v s ≤ M.μ.mean (fun p => v p.1) + K * R := by
  choose k hk hp using fun s t : ↥M.C =>
    M.path (M.connect s s.property t t.property)
  let K := ∑ s, ∑ t, k s t
  refine ⟨K, sum_nonneg fun _ _ => sum_nonneg fun _ _ => hk _ _, ?_⟩
  intro s hs v R hR hb
  obtain ⟨u,hu,hm⟩ := exists_max_image M.C v ⟨s,hs⟩
  have cmp (p : S × D) (h : 0 < M.μ.mass p) : v s - K*R ≤ v p.1 := by
    let a : ↥M.C := ⟨u,hu⟩
    let c : ↥M.C := ⟨p.1,M.support p h⟩
    have hk' : k a c ≤ K :=
      (single_le_sum (f := k a) (fun _ _ => hk _ _) (mem_univ c)).trans
        (single_le_sum (f := fun s => ∑ t, k s t)
          (fun _ _ => sum_nonneg fun _ _ => hk _ _) (mem_univ a))
    have step : v u - v p.1 ≤ K * R :=
      (hp a c v R hR hm hb).trans (mul_le_mul_of_nonneg_right hk' hR)
    linarith only [step,hm s hs]
  have h := M.μ.mono_support (f := fun _ => v s - K * R) (g := fun p => v p.1) cmp
  rw [Law.const] at h
  exact sub_le_iff_le_add.mp h


variable [Nonempty D]

def next (u : I → ℝ) (l : List (S → D)) (s : S) : D :=
  (exists_min_image univ
    (fun d => dot u (M.r s d) + (M.P s d).mean (M.score u l)) univ_nonempty).choose

def best (u : I → ℝ) : ℕ → List (S → D)
  | 0 => []
  | n+1 => let l := best u n; M.next u l :: l

theorem best_length (u : I → ℝ) (n : ℕ) : (M.best u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [best,List.length_cons,ih]

theorem best_step (u : I → ℝ) (n : ℕ) (s : S) (d : D) :
    M.score u (M.best u (n+1)) s ≤ dot u (M.r s d) +
      (M.P s d).mean (M.score u (M.best u n)) := by
  rw [best, score_cons]
  exact (exists_min_image univ (fun j => dot u (M.r s j) +
    (M.P s j).mean (M.score u (M.best u n))) univ_nonempty).choose_spec.2 d (mem_univ _)

theorem best_mean (u : I → ℝ) (n : ℕ) :
    M.μ.mean (fun p => M.score u (M.best u n) p.1) ≤ 0 := by
  induction n with
  | zero => simp [best,score,dot,val,Law.const]
  | succ n ih =>
    refine (M.μ.mono (fun p => M.best_step u n p.1 p.2)).trans ?_
    rw [Law.add, dot_zero, zero_add]
    exact (M.invariant (M.score u (M.best u n))).le.trans ih

theorem best_shift (u : I → ℝ) {R : ℝ} (hb : ∀ s d, |dot u (M.r s d)| ≤ R)
    (n : ℕ) (s : S) : M.score u (M.best u n) s ≤ M.score u (M.best u (n+1)) s + R := by
  induction n generalizing s with
  | zero =>
    simp only [best,score_cons]
    have hz : M.score u [] = fun _ => 0 := by funext t; simp [score,dot,val]
    rw [hz, Law.const]
    linarith only [(abs_le.mp (hb s (M.next u [] s))).1]
  | succ n ih =>
    let d := M.next u (M.best u (n+1)) s
    have h := (M.P s d).mono ih
    rw [Law.add,Law.const] at h
    change _ ≤ M.score u (M.next u (M.best u (n+1)) :: M.best u (n+1)) s + R
    rw [score_cons]
    exact (M.best_step u n s d).trans (by
      dsimp only [d] at h ⊢
      linarith only [h])

theorem uniform_scalar :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : I → ℝ) (R : ℝ), 0 ≤ R →
      (∀ s d, |dot u (M.r s d)| ≤ R) →
      ∀ n s, s ∈ M.C → M.score u (M.best u n) s ≤ K * R := by
  obtain ⟨K,hK,hs⟩ := M.span
  refine ⟨2*K,by positivity,?_⟩
  intro u R hR hb n s hs'
  have cmp (t : S) (_ : t ∈ M.C) (d : D) :
      M.score u (M.best u n) t ≤ (M.P t d).mean (M.score u (M.best u n)) + 2*R := by
    linarith only [M.best_shift u hb n t, M.best_step u n t d, (abs_le.mp (hb t d)).2]
  have h := hs s hs' _ _ (by positivity : 0 ≤ 2*R) cmp
  linarith only [h,M.best_mean u n]


#print axioms uniform_scalar
end Menu
end UE.Game.Occupation
