import UniformEquilibrium.NestedSound

/-! The density bounds can depend on the fixed cutoff. Only the
total change in a marginal needs to vanish with the exit probability. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Device
variable (T : Device I S) (G : Game A)

theorem bounds : ∃ L M : ℝ, 0 < L ∧ 1 ≤ M ∧ ∀ s (x : Mix A s) i k d,
    L ≤ T.factor G x i k d ∧ T.factor G x i k d ≤ M := by
  have small : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i k, l ≤ T.ratio i k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    exact mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (T.positive i k))
  obtain ⟨l,hl,hp,ho⟩ := (small.and ((show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin).and
    (show ∀ᶠ l : ℝ in 𝓝[>] 0, l ≤ 1 from mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds zero_lt_one)))).exists
  have large : ∀ᶠ M : ℝ in atTop, ∀ i k, T.ratio i k ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨M,hM,one⟩ := (large.and (eventually_ge_atTop 1)).exists
  exact ⟨l,M,hp,one,fun _ _ i k _ =>
    ⟨le_interp (ramp_mem _ _) ho (hl i k),interp_le (ramp_mem _ _) one (hM i k)⟩⟩

theorem bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ s (x : Mix A s) i j d,
    (T.tilt G x i j).mass d ≤ K * (x j).mass d := by
  obtain ⟨L,M,hl,hm,bd⟩ := T.bounds G
  have pm := zero_le_one.trans hm
  refine ⟨M/L,div_nonneg pm hl.le,?_⟩
  intro s x i k d
  have le : L ≤ (x k).mean (T.factor G x i k) :=
    ((x k).const L).symm.le.trans ((x k).mono (fun a => (bd _ x i k a).1))
  have di : T.density G x i k d ≤ M/L :=
    (div_le_div_iff₀ (T.normal_pos G x i k) hl).mpr
      (mul_le_mul (bd s x i k d).2 le hl.le pm)
  exact (mul_le_mul_of_nonneg_left di ((x k).pos d)).trans_eq (mul_comm _ _)

variable {T} {m : S → I → ℝ}

theorem Sound.control (h : T.Sound m η α C) (G : Game A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s (x : Mix A s) i, TiltBound G C x (T.tilt G x i) K := by
  obtain ⟨L,M,hl,hm,bd⟩ := T.bounds G
  have pm := zero_le_one.trans hm
  have hr := T.pos
  refine ⟨Fintype.card I * (2*(M/T.r)/L),by positivity,?_⟩
  intro s x i
  refine tilt_bound x _ (T.factor G x i) hr hl pm (fun k d => (bd _ x i k d).1)
    ?_ ?_ (T.tilt_eq G x i)
  · intro k d
    obtain ⟨lo,hi⟩ := bd s x i k d
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro k d hd
  rw [← chance_eq]
  have hi : T.r ≤ T.risk G x k d := le_of_not_gt fun lt =>
    hd (by rw [factor,ramp_zero hr lt.le,interp_zero])
  exact hi.trans ((G.response x k d).mono (h.ray k))

def Tested (T : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  ∀ x ∈ T.Z G C s, ∀ (a : Joint A s) (H : Finset I) (q : ℝ) (π : Law S),
    G.MinimalExit C x a H q π → (∀ i ∈ H, (x i).mass (a i) = 0) →
    (∀ i ∈ H, ∀ d, T.score G s x i d ≤ T.score G s x i (a i)) →
    (joint (force x a H)).mean (T.F G s x) < 0

variable {G} {D : G.Data}
theorem Sound.top [∀ s i, Nonempty (A s i)] (h : T.Sound D.m η α C)
    (hn : C.Nonempty) (pos : ∀ i, 0 < T.w i)
    (test : ∀ s ∈ C, T.Tested G C s)
    (index : ∀ s ∈ C, ind (T.score G s) (T.Z G C s) ≠ 0) :
    ∃ s ∈ C, G.Statewise s := by
  obtain ⟨K,hK,bd⟩ := h.control G
  let R : Tests G D.m (fun i => α i + η) C := {
    common := fun _ hs => funext (fun i => h.tight i (pos i).ne' _ hs)
    g := T.score G
    cg := fun s _ => T.continuous_score G s
    tilt := fun _ => T.tilt G
    continuous := fun _ i => (varies_const T).tilt G continuous_id i
    own := fun _ _ => T.own G
    dominates := fun _ _ => h.dominates G
    l := T.w
    pos := pos
    K := K
    nonneg := hK
    bound := fun s _ => bd s
    F := T.F G
    cf := fun _ _ => (varies_const T).corner G continuous_id
    inactive := fun _ _ => h.off G
    identity := fun s _ => T.identity G s
  }
  exact R.solved (D := D) hn test index

#print axioms bounded
#print axioms Sound.top
end Device
end UE.Game.Nested
