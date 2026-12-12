import UniformEquilibrium.NestedBirthBase

/-! Initial index at a birth. At the start every tilt is one, and
the scores agree with the ordinary game up to a playerwise constant. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

section
omit [Fintype S]

omit [DecidableEq I] [Fintype I] in
theorem same_equilibria {L F : Score A s}
    (h : ∀ x i d, L x i d = F x i d - w i) : eqSet L = eqSet F := by
  ext x
  simp only [mem_eqSet,h,sub_le_sub_iff_right]

omit [DecidableEq I] in
theorem shift_index [∀ s i, Nonempty (A s i)] {L F : Score A s}
    {Z : Set (Mix A s)} (hL : Continuous L) (hi : Isolated L Z)
    (h : ∀ x i d, L x i d = F x i d - w i) : ind L Z = ind F Z := by
  let T (p : ℝ) : Score A s := fun x i d => L x i d + p * w i
  have ht : Continuous (fun q : ℝ × Mix A s => T q.1 q.2) := by
    refine continuous_pi fun i => continuous_pi fun d => ?_
    exact ((continuous_apply d).comp ((continuous_apply i).comp
      (hL.comp continuous_snd))).add (continuous_fst.mul continuous_const)
  have he (p : ℝ) : eqSet (T p) = eqSet L := by
    ext x
    simp only [mem_eqSet,T,add_le_add_iff_right]
  have sub (p : ℝ) : Z ⊆ eqSet (T p) := by rw [he]; exact hi.1
  have hd : IsClosed {q : ℝ × Mix A s | q.2 ∈ eqSet (T q.1) \ Z} := by
    simp only [he]
    exact hi.2.2.preimage continuous_snd
  have hi' := ind_constant (G := T) (B := fun _ => Z) ht sub (hi.2.1.preimage continuous_snd)
    hd 0 1
  have zero : T 0 = L := by funext x i d; simp [T]
  have one : T 1 = F := by funext x i d; simp [T,h]
  rwa [zero,one] at hi'
end

theorem score_zero (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (v : S → I → ℝ)
    (F : (I → ℝ) → ℝ) (hr : 0 < r) (h : ∀ t ∈ C, v t = w)
    (x : Mix A s) (i : I) (d : A s i) :
    ((scheme D η C w v F 0).game r hr).score G s x i d = G.ordinary s v x i d - w i := by
  let L := scheme D η C w v F 0
  let T := L.game r hr
  have ratio (j k : I) : T.ratio j k = 1 := by
    change L.price r k j / L.book.weight r j = 1
    have eq : L.price r k j = L.book.weight r j := rfl
    rw [eq,div_self (L.weight_pos hr j).ne']
  have he (k : I) (d : A s k) : T.factor G x i k d = 1 := by
    rw [Device.factor,ratio,interp_self]
  have ht : T.tilt G x i = x := by
    funext j
    apply mass_injective
    funext a
    have hh := T.tilt_eq G x i j a
    simpa only [funext (he j),Law.const,mul_one] using hh
  have hi : T.inc G x i d = fun t => v t i - w i := by
    funext t
    have low : T.low i t = delta C w v i t := by
      simp only [T,L,Scheme.game,scheme,interp_zero,ite_self]
    have high : T.high i t = delta C w v i t := rfl
    rw [Device.inc,low,high,interp_self,delta]
    split
    · simp [h t ‹_›]
    rfl
  change T.score G s x i d = _
  rw [Device.score,ht,hi,Law.sub,Law.const,response_mean]
  rfl

variable [∀ s i, Nonempty (A s i)]
variable {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem selected (h : F.Birth C) (hs : s ∈ C) (_hs₀ : s₀ ∈ C) (hr : 0 < r) :
    ((scheme D η C w u (V s₀) 0).game r hr).Z G C s = G.selected s u (U s) := by
  have B := h.1
  have fix : ∀ t ∈ C, u t = w := fun t ht => B.fixed t (B.sub ht)
  rw [Device.Z,same_equilibria (score_zero D η C w u (V s₀) hr fix),h.2.1 s hs]
  ext x
  refine and_congr_right (fun hx => ?_)
  constructor
  · intro hzero
    have stay : G.Stays C x := hazard_closed (le_of_eq hzero)
    exact Set.mem_singleton_iff.mpr (by
      funext i
      exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
        (fun t ht => by rw [fix t (stay t ht)])).trans ((transition G x).const _))
  intro hout
  have he : G.output u x = w := Set.mem_singleton_iff.mp hout
  have htop : V s (G.output u x) = b := by rw [he,B.level s (B.sub hs)]
  have hstay := (B.toPending.top_iff (B.sub hs) hx).mp htop
  exact hazard_zero (B.safe hs hx hstay).1

theorem carries_zero (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : SeedGap G D η V C w u b g) :
    (scheme D η C w u (V s₀) 0).Carries G C s (n s) := by
  have B := h.1
  have ok := ready B hs₀ B.inputs (Set.left_mem_Icc.mpr zero_le_one) hg gap
  filter_upwards [ok.passes hs] with r tests hr
  have iso := (ok.toCorrect.sound hr).isolated hs (tests hr)
  have heq := shift_index (Device.continuous_score _ _ _) iso
    (score_zero D η C w u (V s₀) hr (fun t ht => B.fixed t (B.sub ht)))
  rw [Device.number,heq,selected h hs hs₀ hr,F.worth s (B.unsolved s (B.sub hs))]
  exact le_rfl


omit [∀ s i, Nonempty (A s i)] in
theorem family_interpolate (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (u : S → I → ℝ) (F : (I → ℝ) → ℝ) :
    Scheme.Family (fun z : Set.Icc (0:ℝ) 1 => scheme D η C w u F z.val) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const⟩
  intro i t
  by_cases hi : i ∈ members D η C w
  · simp only [scheme,hi,↓reduceIte,interp]
    fun_prop
  simp only [scheme,hi,↓reduceIte]
  exact continuous_const

theorem carries_one (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : SeedGap G D η V C w u b g) :
    (scheme D η C w u (V s₀) 1).Carries G C s (n s) := by
  let L := fun z : Set.Icc (0:ℝ) 1 => scheme D η C w u (V s₀) z.val
  let z₀ : Set.Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let z₁ : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let _ : PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have B := h.1
  have ok (z : Set.Icc (0:ℝ) 1) : (L z).Ready G D.m η w C g :=
    ready B hs₀ B.inputs z.property hg gap
  obtain ⟨M,hM,bd⟩ := (L z₀).bounded
  refine Scheme.move (F := L) (β := fun _ => w)
    (family_interpolate D η C w u (V s₀)) (fun z => (ok z).toCorrect) hs ?_
    z₀ z₁ (carries_zero h hs hs₀ hg gap)
  filter_upwards [Scheme.common_tests (ok z₀).valid hg hM] with r tests hr z
  exact tests hr (L z) rfl w le_rfl (ok z).toCorrect
    ((ok z).rates.high (ok z).toCorrect (ok z).sup bd) s hs

#print axioms carries_zero
#print axioms carries_one
end UE.Game.Nested.Birth
