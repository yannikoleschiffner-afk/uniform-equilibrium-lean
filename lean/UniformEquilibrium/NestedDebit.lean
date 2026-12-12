import UniformEquilibrium.NestedAccount

/-! A new test may discount the last loss if the action is already
exceptional at an earlier contact. In this case the preceding estimate
alone pays for the whole new test, uniformly in its activation level. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {M r g z : ℝ} {T : Account I S}
    {k : I} {U : Finset S} {d l : S → ℝ}

theorem absorb {p q v : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hg : 0 ≤ g)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 2*r*(M+g) ≤ b)
    (hp : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (high : v ≤ M*q) (low : q ≤ r/2 → v ≤ M*q - g*p) :
    r^2 * (v + g*p) ≤ b*q := by
  by_cases h : q ≤ r/2
  · have le : r^2*M ≤ b := by
      calc
        _ ≤ 2*r*(M+g) := mul_le_mul (by nlinarith) (by linarith) hM (by positivity)
        _ ≤ _ := hs
    refine (mul_le_mul_of_nonneg_left (show v + g*p ≤ M*q by linarith [low h])
      (sq_nonneg r)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le hq
  have large : r ≤ 2*q := by linarith
  calc
    _ ≤ r^2 * (M+g) := mul_le_mul_of_nonneg_left
      (add_le_add (high.trans (mul_le_of_le_one_right hM hq1)) (mul_le_of_le_one_right hg hp)) (sq_nonneg _)
    _ = 2*r*(M+g) * (r/2) := by ring
    _ ≤ b*q := mul_le_mul hs (by linarith) (by positivity) hb.le

def Pricing (C B : Finset S) (d l : S → ℝ) (M g : ℝ) : Prop :=
  (∀ t, d t ≤ M * outside C t) ∧
  ∀ t, l t ≤ M * outside C t - g * outside B t

theorem priced {p : Law S} {v : ℝ} {n : ℕ}
    (h : Pricing C B d l M g) (sub : C ⊆ U)
    (ha : (Entry.mk U d l n).Allows p r v) :
    v ≤ M * p.mean (outside C) ∧
    (p.mean (outside C) ≤ r/2 → v ≤ M * p.mean (outside C) - g * p.mean (outside B)) := by
  constructor
  · exact ha.1.trans ((p.mono h.1).trans_eq (p.smul _ _))
  intro low
  have le : p.mean (outside U) ≤ p.mean (outside C) := by
    refine p.mono fun t => ?_
    unfold outside
    by_cases ht : t ∈ C
    · simp [ht,sub ht]
    simp only [ht,↓reduceIte]
    split <;> norm_num
  have step := (ha.2 (le.trans low)).trans (p.mono h.2)
  simpa only [Law.sub,Law.smul] using step

theorem outside_le (C : Finset S) (p : Law S) : p.mean (outside C) ≤ 1 :=
  (p.mono (g := fun _ => 1) (fun t => by unfold outside; split <;> norm_num)).trans_eq (p.const 1)

namespace Account

theorem Low.add (h : T.Low G m η α C r b)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hb : 0 < b) (hM : 0 ≤ M) (hg : 0 ≤ g)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 2*r*(M+g) ≤ b)
    (price : Pricing C B d l M g) :
    (T.extend k U d l).Low G m η α B r g := by
  intro s hB x hx a J stay small f hf
  let p := transition G (force x a J)
  obtain ⟨old,new⟩ := T.extend_allows hk hf
  have prev := h s (sub hB) x ⟨hx.1.mono sub,hx.2⟩ a J
    (fun K hK => (stay K hK).mono sub) small f old
  obtain ⟨hi,lo⟩ := priced price sub' new
  have step := absorb hb hM hg hr hr' hs (outside_le B p)
    (hazard_nonneg (G := G) (C := C) (force x a J)) (outside_le C p) hi lo
  change r^2 * (f k + g * hazard G B (force x a J)) ≤ b * hazard G C (force x a J) at step
  rw [extend_total T hk hμ]
  change _ ≤ -(g * (r^2)^T.depth.succ) * _
  rw [pow_succ]
  linarith only [prev, mul_le_mul_of_nonneg_left step
    (show 0 ≤ (r^2)^T.depth by positivity)]

theorem Valid.priced (h : T.Valid G m η α C)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hM : 0 ≤ M) (hg : 0 < g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z l, 0 ≤ z → z ≤ g → Pricing C B d l M z →
      (T.extend k U d l).Low G m η α B r z := by
  obtain ⟨b,hb,low⟩ := h
  have lim : Tendsto (fun r : ℝ => 2*r*(M+g)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 2*r*(M+g)) := by fun_prop
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [mul_zero,zero_mul] using hh
  filter_upwards [low,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
      lim.eventually (ge_mem_nhds hb)] with r lowr hr hr' small
  intro z l hz hzg price
  refine lowr.add hk hμ sub sub' hb hM hz hr hr' ?_ price
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hzg _)
    (mul_nonneg (by norm_num) (le_of_lt hr))) small

theorem Valid.add (h : T.Valid G m η α C)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hM : 0 ≤ M) (hg : 0 < g) (price : Pricing C B d l M g) :
    (T.extend k U d l).Valid G m η α B :=
  ⟨g,hg,(h.priced (d := d) hk hμ sub sub' hM hg).mono fun _ hr => hr g l hg.le le_rfl price⟩

#print axioms Valid.add
end Account
end UE.Game.Nested
