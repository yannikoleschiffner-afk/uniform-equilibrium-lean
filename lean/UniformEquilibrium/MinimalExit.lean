import UniformEquilibrium.Coalition

/-! A minimal joint exit, or a unilateral exit with zero conditional
excess for its owner, generates the required family of rare departures. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Correction
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem continuous_hazard (C : Finset S) (i : I) (d : A s i) :
    Continuous (fun x : Mix A s => (G.kernel C x i).p d) := by
  apply continuous_finsetSum
  intro t _
  by_cases ht : t ∈ C
  · simp only [kernel, ht, ↓reduceIte]
    exact continuous_const
  simp only [kernel, ht, ↓reduceIte]
  exact continuous_play_mean i (fun a => (G.move s a).mass t) d

variable {G} {C : Finset S} {x : Mix A s} {a : Joint A s}
    {H : Finset I} {q : ℝ} {ρ : Law S} {η : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem Stays.zero_exit (h : G.Stays C x) (t : S) :
    (if t ∈ C then 0 else (transition G x).mass t) = 0 := by
  split
  · rfl
  · exact le_antisymm (le_of_not_gt fun hp => ‹t ∉ C› (h t hp)) ((transition G x).pos _)

theorem Stays.zero_entry (h : G.Stays C x) (i : I) (d : A s i)
    (hd : 0 < (x i).mass d) (t : S) : (G.kernel C x i).exit d t = 0 := by
  have hz : G.Exit C x 0 (Discounted.pure s) :=
    fun t => by simpa only [zero_mul] using h.zero_exit t
  have law := hz.law i t
  rw [zero_mul] at law
  have ub : (x i).mass d * (G.kernel C x i).exit d t ≤ 0 :=
    (single_le_sum (f := fun b => (x i).mass b * (G.kernel C x i).exit b t)
      (fun b _ => mul_nonneg ((x i).pos b) ((G.kernel C x i).pos b t))
      (mem_univ d)).trans_eq law
  exact le_antisymm (nonpos_of_mul_nonpos_right ub hd) ((G.kernel C x i).pos _ _)

theorem MinimalExit.base (h : G.MinimalExit C x a H q ρ) : G.Stays C x := by
  have he : force x a ∅ = x := by funext j; simp [force]
  exact he ▸ h.stay ∅ (empty_ssubset.mpr h.active)

theorem MinimalExit.regular (h : G.MinimalExit C x a H q ρ) (i : I) (hi : H ≠ {i})
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ d, 0 < (tremble x a H n i).mass d →
      (G.kernel C (tremble x a H n) i).p d ≤ δ := by
  refine eventually_all.mpr fun d => ?_
  by_cases ha : 0 < (x i).mass d ∨ (i ∈ H ∧ d = a i)
  · have zero (t) : (G.kernel C x i).exit d t = 0 := by
      rcases ha with hp | ⟨hm, rfl⟩
      · exact h.base.zero_entry i d hp t
      have sub : ({i} : Finset I) ⊂ H :=
        ⟨singleton_subset_iff.mpr hm, fun he => hi (Subset.antisymm he (singleton_subset_iff.mpr hm))⟩
      have hs := (h.stay {i} sub).zero_exit t
      rw [force_one] at hs
      exact hs
    have hz : (G.kernel C x i).p d = 0 := by simp only [Kernel.p, zero, sum_const_zero]
    have lim := ((G.continuous_hazard C i d).tendsto x).comp (tremble_limit x a H)
    filter_upwards [lim.eventually (ge_mem_nhds (hz.trans_lt hd))] with n hn _
    exact hn
  exact Eventually.of_forall fun n hp => (ha (tremble_support x a H n i d hp)).elim

theorem MinimalExit.special (h : G.MinimalExit C x a H q ρ) (i : I) (hi : H = {i})
    (hz : ρ.mean (offset w u i) = 0) (n : ℕ) :
    ∀ d, 0 < (tremble x a H n i).mass d →
      (G.kernel C (tremble x a H n) i).row (offset w u i) d = 0 := by
  subst H
  intro d hd
  have eq : Function.update (tremble x a {i} n) i (Discounted.pure d) =
      Function.update x i (Discounted.pure d) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj, tremble]
  have same (t) : (G.kernel C (tremble x a {i} n) i).exit d t =
      (G.kernel C x i).exit d t := by simp only [kernel, response, eq]
  simp only [Kernel.row, same]
  rcases tremble_support x a {i} n i d hd with hp | ⟨_, rfl⟩
  · simp only [h.base.zero_entry i d hp, zero_mul, sum_const_zero]
  have hm (t : S) : (G.kernel C x i).exit (a i) t = q * ρ.mass t := by
    have e := h.exit t
    rw [force_one] at e
    exact e
  simp only [hm, mul_assoc, ← mul_sum]
  change q * ρ.mean (offset w u i) = 0
  rw [hz, mul_zero]

theorem MinimalExit.departure (h : G.MinimalExit C x a H q ρ)
    (hη : 0 < η) (safe : G.Admits D.m w (3*η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0) :
    G.Departure D η C s w u ρ := by
  intro ε hp
  let δ := min ε (1/2)
  have pd : 0 < δ := lt_min hp (by norm_num)
  let y := tremble x a H
  have near : ∀ᶠ n in atTop, ∀ i d, G.ordinary s D.m (y n) i d ≤ w i + 5 * η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have lim := ((continuous_play_mean i
      (fun b : Joint A s => (G.move s b).mean (fun t => D.m t i)) d).tendsto x).comp
      (tremble_limit x a H)
    exact lim.eventually (ge_mem_nhds ((safe.2 i d).trans_lt (by linarith)))
  have adm : ∀ᶠ n in atTop, ∀ i,
      (G.kernel C (y n) i).Admissible (offset w u i) δ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : H = {i}
    · exact Eventually.of_forall fun n => Or.inr (h.special i hi (neutral i hi) n)
    exact (h.regular i hi pd).mono fun n hn => Or.inl hn
  have lim : Tendsto (fun n : ℕ => (1 / (n+1 : ℝ)) ^ H.card * q) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.pow H.card).mul_const q
    rwa [zero_pow (card_pos.mpr h.active).ne', zero_mul] at ht
  obtain ⟨n, sn, an, hn⟩ := (near.and (adm.and (lim.eventually (ge_mem_nhds pd)))).exists
  have pq := h.positive
  exact ⟨y n, _, δ, min_le_left _ _, by positivity, hn, min_le_right _ _, h.scale n, an, sn⟩


theorem Exit.outside (h : G.Exit C x q ρ) (hq : 0 < q)
    (t : S) (ht : 0 < ρ.mass t) : t ∉ C := by
  intro hi
  have he := h t
  rw [ite_eq_left hi] at he
  exact (mul_pos hq ht).ne he

theorem MinimalExit.direction {c : ℝ} (h : G.MinimalExit C x a H q ρ)
    (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3*η) C) (hs : s ∈ C)
    (safe : G.Admits D.m w (3*η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0) :
    (∑ i, gradient (V s) w i * ρ.mean (offset w u i)) +
      c * (ρ.mean G.killed + ρ.mean (fun t => sq (u t - w))) ≤
        ρ.mean (fun t => G.live V t (u t)) - V s w :=
  hV.direction ha hbox hη lη hu conn hs (h.departure hη safe neutral)

theorem MinimalExit.negative {c : ℝ} (h : G.MinimalExit C x a H q ρ)
    (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3*η) C) (hs : s ∈ C)
    (safe : G.Admits D.m w (3*η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0)
    (low : ∀ t ∉ C, G.live V t (u t) < V s w) :
    ∑ i, gradient (V s) w i * ρ.mean (offset w u i) < 0 := by
  have hd := h.direction hV ha hbox hη lη hu conn hs safe neutral
  have out := ρ.below (f := fun t => G.live V t (u t))
    (fun t ht => low t (h.exit.outside h.positive t ht))
  have hz : 0 ≤ ρ.mean G.killed :=
    ρ.nonneg fun t => by unfold killed; split <;> norm_num
  have hv := ρ.nonneg (f := fun t => sq (u t - w)) fun t => sq_pos _
  exact lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg hV.positive.le (add_nonneg hz hv))) (hd.trans_lt (sub_neg.mpr out))

#print axioms MinimalExit.departure
#print axioms MinimalExit.direction
#print axioms MinimalExit.negative
end UE.Game
