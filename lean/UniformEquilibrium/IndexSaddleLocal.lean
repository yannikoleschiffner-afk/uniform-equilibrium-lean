import UniformEquilibrium.IndexRectangle
import UniformEquilibrium.Heights

/-! Local continuation on a closed slice. It suffices to exclude escape from
the slice near its original equilibria, jointly in point and parameter. -/
noncomputable section
namespace UE.Index
open Filter Topology Discounted
open scoped Classical
variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {M : ∀ i, Finset (A s i)} {x z : Mix A s}

variable {P : Type} [TopologicalSpace P] {F : P → Score A s}
    {R : Set (Mix A s)} {p : P}

omit [Fintype I] in
theorem equilibrium_graph (hc : Continuous (fun q : P × Mix A s => F q.1 q.2)) :
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} := by
  simp_rw [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun q : P × Mix A s => F q.1)
    continuous_snd hc) continuous_snd

theorem ind_slice (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (hr : IsClosed R) (he : ∀ x ∈ eqSet (F p) ∩ R, ∀ᶠ q : P × Mix A s in 𝓝 (p,x),
      q.2 ∈ eqSet (F q.1) → q.2 ∈ R) :
    Isolated (F p) (eqSet (F p) ∩ R) ∧
    ∀ᶠ t in 𝓝 p, ind (F t) (eqSet (F t) ∩ R) = ind (F p) (eqSet (F p) ∩ R) := by
  let bad := {q : P × Mix A s | q.2 ∈ eqSet (F q.1) ∧ q.2 ∉ R}
  have cg := equilibrium_graph hc
  have hb : closure bad ⊆ {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} :=
    closure_minimal (fun _ hx => hx.1) cg
  let Q := {t | ∀ x ∈ R, (t,x) ∉ closure bad}
  have hq : Q ∈ 𝓝 p := by
    refine hr.isCompact.eventually_forall_of_forall_eventually
      (P := fun t x => (t,x) ∉ closure bad) ?_
    intro x hx
    refine isClosed_closure.isOpen_compl.mem_nhds ?_
    intro hh
    obtain ⟨q,hq,hq',hq''⟩ := mem_closure_iff_nhds.mp hh _ (he x ⟨hb hh,hx⟩)
    exact hq'' (hq hq')
  have hp := mem_of_mem_nhds hq
  have cc : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hs : IsClosed {q : Q × Mix A s | q.2 ∈ eqSet (F q.1.val) ∩ R} :=
    (cg.preimage cc).inter (hr.preimage continuous_snd)
  have hd : IsClosed {q : Q × Mix A s |
      q.2 ∈ eqSet (F q.1.val) \ (eqSet (F q.1.val) ∩ R)} := by
    have eq : {q : Q × Mix A s | q.2 ∈ eqSet (F q.1.val) \ (eqSet (F q.1.val) ∩ R)} =
        (fun q : Q × Mix A s => (q.1.val,q.2)) ⁻¹' closure bad := by
      ext q
      exact ⟨fun hx => subset_closure ⟨hx.1,fun hy => hx.2 ⟨hx.1,hy⟩⟩,
        fun hx => ⟨hb hx,fun hy => q.1.property _ hy.2 hx⟩⟩
    rw [eq]
    exact isClosed_closure.preimage cc
  have cp : Continuous (fun x : Mix A s => ((⟨p,hp⟩ : Q),x)) :=
    continuous_const.prodMk continuous_id
  refine ⟨⟨Set.inter_subset_left,hs.preimage cp,hd.preimage cp⟩,?_⟩
  rw [← nhdsWithin_eq_nhds.mpr hq,nhdsWithin_eq_map_subtypeVal hp,eventually_map]
  have hc' := hc.comp cc
  simp only [Function.comp_def] at hc'
  exact ind_locally_constant (G := fun t : Q => F t.val) (B := fun t => eqSet (F t.val) ∩ R)
    hc' (fun _ => Set.inter_subset_left) hs hd ⟨p,hp⟩

/- A fixed point in the rectangle is unique if the internal scores pull
strictly toward the given mixed action. -/
omit [Fintype I] [∀ s i, Nonempty (A s i)] in
theorem pull_unique {δ : ℝ} (hd : 0 < δ) (hz : z ∈ rectangle M)
    (hx : x ∈ rectangle M) (hg : x ∈ eqSet g)
    (h : ∀ i d, d ∈ M i → g x i d = δ * ((z i).mass d - (x i).mass d)) : x = z := by
  funext i
  apply mass_injective
  have le (d) : (x i).mass d ≤ (z i).mass d := by
    by_contra! hgt
    have hp := ((z i).pos d).trans_lt hgt
    have hneg : g x i d < 0 := by
      rw [h i d (hx i d hp)]
      exact mul_neg_of_pos_of_neg hd (sub_neg.mpr hgt)
    have lt : ∑ b, (z i).mass b < ∑ b, (x i).mass b := by
      refine Finset.sum_lt_sum (fun b _ => ?_) ⟨d,Finset.mem_univ _,hgt⟩
      rcases ((z i).pos b).eq_or_lt with he | hb
      · exact he.symm.le.trans ((x i).pos b)
      have hh := (hg i d hp b).trans_lt hneg
      rw [h i b (hz i b hb)] at hh
      exact (sub_neg.mp (neg_of_mul_neg_right hh hd.le)).le
    rw [Law.total,Law.total] at lt
    exact lt_irrefl _ lt
  exact funext fun d => le_antisymm (le d) (le_of_not_gt fun hlt => by
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => le b)
      ⟨d,Finset.mem_univ _,hlt⟩
    rw [Law.total,Law.total] at lt
    exact lt_irrefl _ lt)

#print axioms ind_slice
#print axioms pull_unique

theorem pull_index (hg : Continuous g) {δ : ℝ} (hd : 0 < δ) (hz : z ∈ rectangle M)
    (h : ∀ x ∈ rectangle M, ∀ i d, d ∈ M i →
      g x i d = δ * ((z i).mass d - (x i).mass d))
    (hneg : ∀ i d, d ∉ M i → g z i d < 0) : ind g (eqSet g ∩ rectangle M) = 1 := by
  let P := Set.Icc (0:ℝ) 1
  let p₀ : P := ⟨0,le_rfl,zero_le_one⟩
  let p₁ : P := ⟨1,zero_le_one,le_rfl⟩
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let k : Score A s := fun x i d =>
    if d ∈ M i then δ * ((z i).mass d - (x i).mass d) else -δ-1
  let F : P → Score A s := fun t x i d => (1-t.val) * g x i d + t.val * k x i d
  have hc : Continuous (fun q : P × Mix A s => F q.1 q.2) := by
    have cp : Continuous (fun q : P × Mix A s => q.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    refine continuous_pi fun i => continuous_pi fun d => Continuous.add
      ((continuous_const.sub cp).mul ((continuous_apply d).comp
        ((continuous_apply i).comp (hg.comp continuous_snd)))) (cp.mul ?_)
    change Continuous (fun q : P × Mix A s => k q.2 i d)
    by_cases hm : d ∈ M i <;> simp only [k,hm,↓reduceIte]
    · exact continuous_const.mul (continuous_const.sub ((continuous_mass d).comp
        ((continuous_apply i).comp continuous_snd)))
    exact continuous_const
  have hi (t : P) (x) (hx : x ∈ rectangle M) (i) (d) (hm : d ∈ M i) :
      F t x i d = δ * ((z i).mass d - (x i).mass d) := by
    simp only [F,h _ hx i d hm,k,hm,↓reduceIte]; ring
  have hz0 (t : P) (i) (d) (hm : d ∈ M i) : F t z i d = 0 := by
    simp [hi t z hz i d hm]
  have ho (t : P) (i) (d) (hm : d ∉ M i) : F t z i d < 0 := by
    simp only [F,k,hm,↓reduceIte]
    rcases t.property.2.eq_or_lt with he | ht
    · rw [he]; linarith
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht) (hneg i d hm))
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 (by linarith))
  have sub (t) : {z} ⊆ eqSet (F t) := by
    rintro x rfl i d hp b
    rw [hz0 t i d (hz i d hp)]
    by_cases hm : b ∈ M i
    · exact (hz0 _ _ _ hm).le
    exact (ho _ _ _ hm).le
  have eq (t) : eqSet (F t) ∩ rectangle M = {z} := by
    ext x
    exact ⟨fun hx => pull_unique hd hz hx.2 hx.1 (hi _ _ hx.2),
      fun hx => ⟨sub _ hx, (Set.mem_singleton_iff.mp hx).symm ▸ hz⟩⟩
  have other : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ {z}} := by
    have es : {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ {z}} =
        {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} ∩
          ⋃ i, ⋃ d ∉ M i, ⋂ b, {q : P × Mix A s | F q.1 q.2 i b ≤ F q.1 q.2 i d} := by
      ext q
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_iInter]
      constructor
      · rintro ⟨hx,hn⟩
        have hno : ¬ ∀ i d, 0 < (q.2 i).mass d → d ∈ M i :=
          fun hh => hn ((eq q.1) ▸ (show q.2 ∈ eqSet (F q.1) ∩ rectangle M from ⟨hx,hh⟩))
        push Not at hno
        obtain ⟨i,d,hp,hm⟩ := hno
        exact ⟨hx,i,d,hm,hx i d hp⟩
      rintro ⟨hx,i,d,hm,hh⟩
      refine ⟨hx,fun he => ?_⟩
      obtain ⟨b,hb⟩ := (z i).some_mass
      have hh' := hh b
      rw [Set.mem_singleton_iff.mp he,hz0 _ _ _ (hz i b hb)] at hh'
      exact (ho _ _ _ hm).not_ge hh'
    rw [es]
    exact (equilibrium_graph hc).inter (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun _ =>
        isClosed_iInter fun b => isClosed_le
          ((continuous_apply b).comp ((continuous_apply i).comp hc))
          ((continuous_apply d).comp ((continuous_apply i).comp hc)))
  have he : eqSet (F p₁) = {z} := by
    refine Set.Subset.antisymm ?_ (sub _)
    intro x hx
    rw [← eq p₁]
    refine ⟨hx,fun i d hp => ?_⟩
    obtain ⟨b,hb⟩ := (z i).some_mass
    by_contra hn
    have hh := hx i d hp b
    simp [F,p₁,k,hn,hz _ _ hb] at hh
    have lower := mul_le_mul_of_nonneg_left
      (show (-1:ℝ) ≤ (z i).mass b - (x i).mass b by
        linarith only [(z i).pos b, mass_le_one (x i) b]) hd.le
    linarith
  have hz' : F p₀ = g := by funext x i d; simp [F,p₀]
  rw [← hz',eq,ind_constant (G := F) (B := fun _ => {z}) hc sub
    (isClosed_singleton.preimage continuous_snd) other p₀ p₁,← he]
  exact ind_all (hc.comp (continuous_const.prodMk continuous_id))

#print axioms pull_index
end UE.Index
