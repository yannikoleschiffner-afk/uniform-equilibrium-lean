import UniformEquilibrium.IndexAmbient
import UniformEquilibrium.IndexDegree

/-! The equilibrium index of an isolated set of score equilibria.
Use the concrete Brouwer degree of the projected best-response residual.
The selection may be any relatively clopen part of the equilibrium set. -/
noncomputable section
namespace UE.Index
open Filter Topology Discounted
variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {T U : Set (Mix A s)} {O V : Set (Space A s)}

open Classical in
def ind (g : Score A s) (T : Set (Mix A s)) : ℝ :=
  if h : ∃ O, Isolates g T O then degree (residual g) h.choose else 0

private theorem degree_empty {n : ℕ} (f : Vec n → Vec n) : degree f ∅ = 0 := by
  have h := additivity f ∅ ∅ ∅ isOpen_empty Bornology.isBounded_empty (by simp)
    isOpen_empty isOpen_empty subset_rfl subset_rfl (Set.disjoint_empty _) (by simp)
  linarith

theorem Isolates.excise (ho : Isolates g T O) (hg : Continuous g)
    (hv : IsOpen V) (hs : V ⊆ O) (hin : ∀ x ∈ T, embed x ∈ V) :
    degree (residual g) O = degree (residual g) V := by
  have eq := additivity (residual g) O V ∅ ho.opened (bounded_box.subset ho.bounded)
    (continuous_residual hg).continuousOn hv isOpen_empty hs (Set.empty_subset _)
    (Set.disjoint_empty _) (by
      rintro z ⟨hz, hn⟩ hzero
      obtain ⟨x, hx, rfl⟩ := (residual_zero g z).mp hzero
      exact hn (Or.inl (hin x (ho.exclude x hx hz))))
  rwa [degree_empty, add_zero] at eq

theorem ind_eq (hg : Continuous g) (ho : Isolates g T O) :
    ind g T = degree (residual g) O := by
  have hex : ∃ V, Isolates g T V := ⟨O, ho⟩
  rw [ind, dite_eq_left hex]
  have hv := hex.choose_spec
  have op := hv.opened.inter ho.opened
  have sub (x) (hx : x ∈ T) := And.intro (hv.inside x hx) (ho.inside x hx)
  exact (hv.excise hg op Set.inter_subset_left sub).trans
    (ho.excise hg op Set.inter_subset_right sub).symm

theorem ind_empty (hg : Continuous g) : ind g ∅ = 0 := by
  have h : Isolates g ∅ ∅ :=
    ⟨isOpen_empty, Set.empty_subset _, by simp, by simp⟩
  rw [ind_eq hg h, degree_empty]

theorem ind_all (hg : Continuous g) : ind g (eqSet g) = 1 := by
  have ho : Isolates g (eqSet g) (box (dim A s)) :=
    ⟨open_box, subset_rfl, fun x _ => embed_mem x, fun _ hx _ => hx⟩
  rw [ind_eq hg ho]
  let F (z : Space A s) := embed (nash g (retract z))
  have hF : Continuous F := continuous_embed.comp
    (continuous_nash (g := fun _ => g) continuous_retract (hg.comp continuous_retract))
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (box (dim A s)), z - t • F z ≠ 0 := by
    intro t ht z hfront hzero
    rw [sub_eq_zero] at hzero
    rw [open_box.frontier_eq] at hfront
    apply hfront.2
    intro k _
    have eq := congrFun hzero k
    simp only [Pi.smul_apply, smul_eq_mul] at eq
    have bd : 0 ≤ F z k ∧ F z k ≤ 1 := embed_bound _ _
    have h₀ := mul_nonneg ht.1 bd.1
    have h₁ := mul_le_of_le_one_left bd.1 ht.2
    exact ⟨by linarith, by linarith [bd.2]⟩
  have hc : Continuous (fun q : ℝ × Space A s => q.2 - q.1 • F q.2) :=
    continuous_snd.sub (continuous_fst.smul (hF.comp continuous_snd))
  have hh := homotopy (fun t z => z - t • F z) _ open_box bounded_box hc.continuousOn hz
  have hzero : (0 : Space A s) ∈ box (dim A s) :=
    fun _ _ => by simp
  have first := normalization _ 0 open_box bounded_box hzero
  simp only [zero_smul, one_smul] at hh
  exact hh.symm.trans first

theorem eqSet_nonempty (hg : Continuous g) : (eqSet g).Nonempty := by
  by_contra he
  have h := ind_all hg
  rw [Set.not_nonempty_iff_eq_empty.mp he, ind_empty hg] at h
  exact zero_ne_one h

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.shrink (ho : Isolates g T O) (hv : IsOpen V) (hs : V ⊆ O)
    (hin : ∀ x ∈ T, embed x ∈ V) : Isolates g T V :=
  ⟨hv, hs.trans ho.bounded, hin, fun x hx h => ho.exclude x hx (closure_mono hs h)⟩

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.remove (ho : Isolates g T O) (hv : Isolates g U V)
    (ht : T ⊆ eqSet g) (hd : Disjoint T U) :
    Isolates g T (O ∩ (closure V)ᶜ) := by
  refine ho.shrink (ho.opened.inter isClosed_closure.isOpen_compl) Set.inter_subset_left ?_
  exact fun x hx => ⟨ho.inside x hx, fun hm => Set.disjoint_left.mp hd hx (hv.exclude x (ht hx) hm)⟩

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.union (ho : Isolates g T O) (hv : Isolates g U V) :
    Isolates g (T ∪ U) (O ∪ V) := by
  refine ⟨ho.opened.union hv.opened, Set.union_subset ho.bounded hv.bounded, ?_, ?_⟩
  · exact fun x h => Or.imp (ho.inside x) (hv.inside x) h
  · intro x hx hh
    rw [closure_union] at hh
    exact Or.imp (ho.exclude x hx) (hv.exclude x hx) hh

theorem ind_union (hg : Continuous g) (ht : Isolated g T) (hu : Isolated g U)
    (hd : Disjoint T U) : ind g (T ∪ U) = ind g T + ind g U := by
  obtain ⟨O, ho⟩ := exists_isolates ht
  obtain ⟨V, hv⟩ := exists_isolates hu
  have h₁ := ho.remove hv ht.1 hd
  have h₂ := hv.remove ho hu.1 hd.symm
  have both := h₁.union h₂
  rw [ind_eq hg both, ind_eq hg h₁, ind_eq hg h₂]
  refine additivity _ _ _ _ both.opened (bounded_box.subset both.bounded)
    (continuous_residual hg).continuousOn h₁.opened h₂.opened Set.subset_union_left
    Set.subset_union_right (Set.disjoint_left.mpr fun _ a b => a.2 (subset_closure b.1)) ?_
  rintro z ⟨hz, hn⟩ hzero
  obtain ⟨x, hx, rfl⟩ := (residual_zero _ _).mp hzero
  exact hn (both.inside x (both.exclude x hx hz))

#print axioms ind_all
#print axioms ind_union


theorem Isolates.avoids (ho : Isolates g T O) (z : Space A s) (hz : z ∈ frontier O) :
    residual g z ≠ 0 := by
  intro eq
  obtain ⟨x, hx, rfl⟩ := (residual_zero g z).mp eq
  rw [ho.opened.frontier_eq] at hz
  exact hz.2 (ho.inside x (ho.exclude x hx hz.1))

variable {P : Type} [TopologicalSpace P] {G : P → Score A s}
    {B : P → Set (Mix A s)}

theorem ind_locally_constant (hg : Continuous (fun q : P × Mix A s => G q.1 q.2))
    (hsub : ∀ p, B p ⊆ eqSet (G p))
    (hs : IsClosed {q : P × Mix A s | q.2 ∈ B q.1})
    (hd : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G q.1) \ B q.1}) (p : P) :
    ∀ᶠ q in 𝓝 p, ind (G q) (B q) = ind (G p) (B p) := by
  have slice (p : P) : Continuous (G p) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have iso : Isolated (G p) (B p) :=
    ⟨hsub p, hs.preimage (continuous_const.prodMk continuous_id),
      hd.preimage (continuous_const.prodMk continuous_id)⟩
  obtain ⟨O, ho⟩ := exists_isolates iso
  let bad : Set (P × Mix A s) :=
    ({q | q.2 ∈ B q.1} ∩ (fun q => embed q.2) ⁻¹' Oᶜ) ∪
    ({q | q.2 ∈ eqSet (G q.1) \ B q.1} ∩ (fun q => embed q.2) ⁻¹' closure O)
  have cb : IsClosed bad := (hs.inter (ho.opened.isClosed_compl.preimage
    (continuous_embed.comp continuous_snd))).union (hd.inter (isClosed_closure.preimage
      (continuous_embed.comp continuous_snd)))
  have good : ∀ᶠ q in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), (q,x) ∉ bad := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun q x => (q,x) ∉ bad) ?_
    intro x _
    refine cb.isOpen_compl.mem_nhds ?_
    rintro (⟨hx, hno⟩ | ⟨⟨hx, hn⟩, hcl⟩)
    · exact hno (ho.inside x hx)
    · exact hn (ho.exclude x hx hcl)
  have hb := bounded_box.subset ho.bounded
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ frontier O) :=
    isCompact_Icc.prod (Brouwer.isCompact_frontier_of_isBounded hb)
  let H (q : P) (t : ℝ) (z : Space A s) :=
    residual (G p) z + t • (residual (G q) z - residual (G p) z)
  have hc : Continuous (fun r : P × ℝ × Space A s => H r.1 r.2.1 r.2.2) := by
    have hc₀ : Continuous (fun r : P × ℝ × Space A s => residual (G p) r.2.2) :=
      (continuous_residual (slice p)).comp (continuous_snd.comp continuous_snd)
    exact hc₀.add ((continuous_fst.comp continuous_snd).smul
      (((continuous_family hg).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).sub hc₀))
  have stay : ∀ᶠ q in 𝓝 p, ∀ w ∈ Set.Icc (0 : ℝ) 1 ×ˢ frontier O, H q w.1 w.2 ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun q w => H q w.1 w.2 ≠ 0) ?_
    intro w hw
    exact hc.continuousAt.eventually_ne (by simpa [H] using ho.avoids _ hw.2)
  filter_upwards [good, stay] with q hq hstay
  have hq' : Isolates (G q) (B q) O := by
    refine ⟨ho.opened, ho.bounded, fun x hx => ?_, fun x hx hcl => ?_⟩
    · by_contra hn
      exact hq x (Set.mem_univ _) (Or.inl ⟨hx, hn⟩)
    · by_contra hn
      exact hq x (Set.mem_univ _) (Or.inr ⟨⟨hx, hn⟩, hcl⟩)
  rw [ind_eq (slice q) hq', ind_eq (slice p) ho]
  have eq := homotopy (H q) O ho.opened hb
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht z hz => hstay (t,z) ⟨ht,hz⟩)
  simpa only [H, zero_smul, add_zero, one_smul, add_sub_cancel] using eq.symm

/-- A function that is locally constant on a preconnected set is constant on it. -/
theorem eq_of_locallyConst {X Y : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → Y} (hloc : ∀ x ∈ S, ∀ᶠ y in nhdsWithin x S, f y = f x)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f a = f b := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  refine hS.constant (fun x hx => ?_) ha hb
  rw [ContinuousWithinAt, nhds_discrete Y, Filter.tendsto_pure]
  exact hloc x hx

/-- Continuation for any connected parameter space, with a clopen
partition of the graph of equilibria. No path or differentiability is required. -/
theorem ind_constant [PreconnectedSpace P]
    (hg : Continuous (fun q : P × Mix A s => G q.1 q.2))
    (hsub : ∀ p, B p ⊆ eqSet (G p))
    (hs : IsClosed {q : P × Mix A s | q.2 ∈ B q.1})
    (hd : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G q.1) \ B q.1}) (p q : P) :
    ind (G p) (B p) = ind (G q) (B q) :=
  eq_of_locallyConst isPreconnected_univ (f := fun t => ind (G t) (B t))
    (fun t _ => (ind_locally_constant hg hsub hs hd t).filter_mono nhdsWithin_le_nhds)
    (Set.mem_univ p) (Set.mem_univ q)

#print axioms ind_constant
end UE.Index
