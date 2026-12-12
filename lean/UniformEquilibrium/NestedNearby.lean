import UniformEquilibrium.NestedFamily

/-! Limit of contact systems. The interval of cutoffs can be common
although the neighborhood isolating the fixed points need not be.
We first fix one positive cutoff in the common interval. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

variable [∀ s i, Nonempty (A s i)]
namespace Scheme
variable {L : Scheme I S} {n a r : ℝ} {Y : Type} [MetricSpace Y]
    {F : Y → Scheme I S} {β : Y → I → ℝ} {p : Y}

theorem cutoff (h : L.Correct D.m η α C) (hs : s ∈ C)
    (test : ∀ t ∈ Set.Ioo (0:ℝ) a, ∀ ht : 0 < t, (L.game t ht).Tested G C s)
    (hr : 0 < r) (ha : r < a) :
    L.Carries G C s n ↔ n ≤ (L.game r hr).number G C s := by
  let R := Set.Ioo (0:ℝ) a
  let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let T (t : R) := L.game t t.property.1
  have ct : Device.Varies T :=
    (family_const L).varies continuous_subtypeVal (fun t => t.property.1)
  have hc := ct.tracks (β := fun _ => α) hs (fun t => h.sound t.property.1)
    (fun t => test _ t.property t.property.1)
  have eq (t : ℝ) (ht : t ∈ R) :
      (L.game t ht.1).number G C s = (L.game r hr).number G C s :=
    hc.constant ⟨t,ht⟩ ⟨r,hr,ha⟩
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ R := Ioo_mem_nhdsGT (hr.trans ha)
  constructor
  · intro hn
    obtain ⟨t,ht,he⟩ := (near.and hn).exists
    exact (he ht.1).trans_eq (eq t ht)
  intro hn
  exact near.mono fun t ht _ => hn.trans_eq (eq t ht).symm

theorem nearby (h : Family F) (hs : s ∈ C) (Z : Set Y) (hp : p ∈ Z)
    (ok : ∀ v ∈ Z, (F v).Correct D.m η (β v) C)
    (tests : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ v ∈ Z, ((F v).game r hr).Tested G C s) :
    ∀ᶠ v in 𝓝 p, v ∈ Z → ∀ n : ℝ, ((F v).Carries G C s n ↔ (F p).Carries G C s n) := by
  obtain ⟨a,ha,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp tests
  obtain ⟨r,hr,hra⟩ := exists_between (show 0 < a from ha)
  have credit (v : Y) (hv : v ∈ Z) (n : ℝ) :
      (F v).Carries G C s n ↔ n ≤ ((F v).game r hr).number G C s :=
    cutoff (ok v hv) hs (fun _ ht ht' => all ht ht' v hv) hr hra
  have tr := ((h.comp (show Continuous (fun x : Z => x.val) from continuous_subtypeVal)).fixed hr).tracks
    (β := fun v : Z => β v) hs (fun v => (ok v v.property).sound hr)
    (fun v => all ⟨hr,hra⟩ hr v v.property)
  have ev := tr.locally ⟨p,hp⟩
  have eq : ∀ᶠ v in 𝓝[Z] p, ((F v).game r hr).number G C s =
      ((F p).game r hr).number G C s := by
    rw [← map_nhds_subtypeVal (x := (⟨p,hp⟩ : Z))]
    exact ev
  filter_upwards [eventually_nhdsWithin_iff.mp eq] with v hv
  intro hz n
  rw [credit v hz,credit p hp,hv hz]

omit [∀ s i, Nonempty (A s i)] in
theorem fixed_tests {b g M : ℝ} (h : L.Correct D.m η α C)
    (hb : 0 < b) (hM : 0 ≤ M) (hs : s ∈ C)
    (lo : L.book.Low G D.m η α C r b) (hi : L.High G D.m η α C g M)
    (hr : L.Large r g M) : (L.game r hr.1).Tested G C s :=
  test h hr.1 hb lo hs hi hM hr

omit [∀ s i, Nonempty (A s i)] in
theorem common_tests {T : Account I S} {w : I → ℝ} {g M : ℝ}
    (valid : T.Valid G D.m η w C) (hg : 0 < g) (hM : 0 ≤ M) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ hr : 0 < r, ∀ L : Scheme I S, L.book = T →
      ∀ α ≤ w, L.Correct D.m η α C → L.High G D.m η α C g M →
      ∀ s ∈ C, (L.game r hr).Tested G C s := by
  obtain ⟨b,hb,low⟩ := valid
  have hc : Continuous (fun r : ℝ => (T.members.card:ℝ)*r*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (T.members.card:ℝ)*r*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [low,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds hg)] with r lo h1 size
  intro hr L hT α ha ok hi s hs
  have lo' : L.book.Low G D.m η α C r b := by
    rw [hT]
    exact fun s hs x hx => lo s hs x ⟨hx.1,fun i d =>
      (hx.2 i d).trans (add_le_add_left (ha i) _)⟩
  exact test ok hr hb lo' hs hi hM ⟨hr,h1,by rw [hT]; exact size⟩

#print axioms cutoff
#print axioms nearby
end Scheme
end UE.Game.Nested
