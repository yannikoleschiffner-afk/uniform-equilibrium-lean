import UniformEquilibrium.NestedAccount

/-! Initializing the successive estimates. The directional inequality
is needed here only for genuine joint departures. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable {m : S → I → ℝ} {M r : ℝ} {T : Account I S}
    {L : Finset I} {d : I → S → ℝ} {μ f : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem mean_linear (p : Law S) (L : Finset I) (μ : I → ℝ) (d : I → S → ℝ) :
    p.mean (fun t => ∑ i ∈ L, μ i * d i t) = ∑ i ∈ L, μ i * p.mean (d i) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

namespace Account
omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem extra_total (T : Account I S) (hr : 0 < r) (hr' : r ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ i ∈ T.members, f i ≤ M) :
    ∑ i ∈ T.members, T.extra r i * f i ≤ T.members.card * r^2 * M := by
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hf i hi) (T.extra_pos hr i).le).trans
    (mul_le_mul_of_nonneg_right (T.extra_bound hr hr' i) hM)

theorem start (hμ : ∀ i, 0 ≤ μ i) (hd : ∀ i ∈ L, ∀ t ∈ C, d i t = 0)
    (hM : 0 ≤ M) (ub : ∀ i ∈ L, ∀ t, d i t ≤ M)
    (test : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x →
      JointLoss G C s (fun t => ∑ i ∈ L, μ i * d i t) x) :
    (initial C L μ d).Valid G m η w C := by
  let T := initial C L μ d
  have hz (t : S) (ht : t ∈ C) : ∑ i ∈ L, μ i * d i t = 0 :=
    sum_eq_zero fun i hi => by rw [hd i hi t ht,mul_zero]
  obtain ⟨b,hb,h⟩ := uniform_probe m w η _ hz test
  have hc : Continuous (fun r : ℝ => (L.card:ℝ)*r^2*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (L.card:ℝ)*r^2*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ⟨b/2, half_pos hb, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hb)),lim.eventually (ge_mem_nhds (half_pos hb))]
    with r hr hr' hsmall hlim
  change r < b/2 at hsmall
  change (L.card:ℝ)*r^2*M ≤ b/2 at hlim
  intro s hs x hx a J stay small f hf
  let p := transition G (force x a J)
  let q := hazard G C (force x a J)
  have hq : 0 ≤ q := hazard_nonneg _
  have bound (i : I) (hi : i ∈ L) : f i ≤ M*q := by
    have hu : f i ≤ p.mean (d i) := (hf i hi).1
    have e (t : S) : d i t ≤ M * outside C t := by
      by_cases ht : t ∈ C
      · simp [hd i hi _ ht,outside,ht]
      simpa only [outside,ht,↓reduceIte,mul_one] using ub i hi t
    exact hu.trans ((p.mono e).trans_eq (p.smul _ _))
  have small' (i : I) (hi : i ∈ J) : chance G C x i (a i) < b :=
    lt_of_le_of_lt (small i hi) (by linarith only [hsmall])
  have step := h s hs x hx a J stay small'
  rw [mean_linear] at step
  have first : ∑ i ∈ L, μ i * f i ≤ -b*q :=
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (show f i ≤ p.mean (d i) from (hf i hi).1) (hμ i)).trans step
  have add := T.extra_total hr hr' (mul_nonneg hM hq) bound
  change ∑ i ∈ L, T.extra r i * f i ≤ L.card * r^2 * (M*q) at add
  change ∑ i ∈ L, (μ i + T.extra r i) * f i ≤ -(b/2 * (r^2)^0) * q
  simp only [add_mul,sum_add_distrib,pow_zero,mul_one]
  linarith only [first,add,mul_le_mul_of_nonneg_right hlim hq]

#print axioms start
end Account
end UE.Game.Nested
