import UniformEquilibrium.AllocationBinary
import UniformEquilibrium.RestrictedRows

/-! Encoding a top rectangle as a switch. Joint actions carry the tag of their source
state, giving a common finite action type for the switching system. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R X : Finset S} {w e z₁ z₀ : I → ℝ} {B : Block D η c V H R a w u}
variable {x : Mix A s}

def destination (G : Game A) (p : Σ t, Joint A t) : S :=
  if h : ∃ t, (G.move p.1 p.2).mass t = 1 then h.choose else p.1

def switchRow (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i)) :
    Switching.Row S (Σ t, Joint A t) where
  acts := (Finset.univ.filter (fun a : Joint A s => ∀ i, a i ∈ M i)).image (Sigma.mk s)
  target := G.destination
  highOne := decide (∃ i, 1 < (M i).card ∧ 0 < e i)

theorem switch_acts (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i))
    {p : Σ t, Joint A t} :
    p ∈ (G.switchRow s e M).acts ↔ ∃ z : Joint A s, (∀ i, z i ∈ M i) ∧ Sigma.mk s z = p := by
  simp [switchRow]

theorem switch_high (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i)) :
    (G.switchRow s e M).highOne = true ↔ ∃ i, 1 < (M i).card ∧ 0 < e i := by
  simp [switchRow]

namespace Block.Rect

theorem deterministic (r : B.Rect s e M) {z : Joint A s} (hz : ∀ i, z i ∈ M i) :
    G.destination ⟨s,z⟩ ∈ R ∧ (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
  obtain ⟨t,ht,he⟩ := r.targets z hz
  have hn : ∃ t, (G.move s z).mass t = 1 := ⟨_,he⟩
  have hh : (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
    unfold destination
    rw [dite_eq_left hn]
    exact hn.choose_spec
  exact ⟨(Law.mass_one_unique _ he (hh.symm ▸ zero_lt_one)).symm ▸ ht,hh⟩

theorem target_mem (r : B.Rect s e M) {p : Σ t, Joint A t}
    (hp : p ∈ (G.switchRow s e M).acts) : G.destination p ∈ R := by
  obtain ⟨z,hz,rfl⟩ := (G.switch_acts s e M).mp hp
  exact (r.deterministic hz).1

theorem corner_score (r : B.Rect s e M) (hx : x ∈ rectangle M)
    {i : I} (hi : 1 < (M i).card) {z : Joint A s} (hz : ∀ j, z j ∈ M j)
    (v : S → I → ℝ) :
    G.ordinary s v x i (z i) = v (G.destination ⟨s,z⟩) i := by
  unfold ordinary
  refine ((Discounted.play i x (z i)).congr_support
    (g := fun _ => v (G.destination ⟨s,z⟩) i) ?_).trans (Law.const _ _)
  intro y hy
  have he : y = z := by
    funext j
    have hh := supported_coord (x := Function.update x i (Discounted.pure (z i))) hy j
    by_cases hj : j = i
    · subst j
      by_contra hn
      simp [Discounted.pure,hn] at hh
    rw [Function.update_of_ne hj] at hh
    by_contra hn
    exact hj (r.unique j i (Finset.one_lt_card.mpr ⟨_,hx j _ hh,_,hz j,hn⟩) hi)
  subst y
  refine ((G.move s z).congr_support (g := fun _ => v (G.destination ⟨s,z⟩) i) ?_).trans
    (Law.const _ _)
  intro t ht
  rw [Law.mass_one_unique _ (r.deterministic hz).2 ht]

/-- Every supported corner is sent to the preferred color, if attainable.
A different corner changes the action of the unique varying player. -/
theorem preferred (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i))
    {y : Joint A s} (hy : 0 < (joint x).mass y) {p : Σ t, Joint A t}
    (hp : p ∈ (G.switchRow s e M).acts)
    (better : G.destination p ∈ X ↔ (G.switchRow s e M).highOne = true) :
    G.destination ⟨s,y⟩ ∈ X ↔ (G.switchRow s e M).highOne = true := by
  have hmy : ∀ j, y j ∈ M j := fun j => hx.2 _ _ (supported_coord hy j)
  obtain ⟨z,hmz,rfl⟩ := (G.switch_acts s e M).mp hp
  by_cases he : y = z
  · subst y; exact better
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hc : 1 < (M i).card := Finset.one_lt_card.mpr ⟨_,hmy i,_,hmz i,hi⟩
  have hb := hx.1 i (y i) (supported_coord hy i) (z i)
  rw [r.corner_score hx.2 hc hmz, r.corner_score hx.2 hc hmy,
    hv _ (r.deterministic hmz).1, hv _ (r.deterministic hmy).1] at hb
  rcases lt_or_gt_of_ne (r.varies i hc) with hn | hn
  · have hh : (G.switchRow s e M).highOne ≠ true := by
      rw [ne_eq, G.switch_high]
      rintro ⟨j,hj,hpos⟩
      exact hn.not_ge ((r.unique j i hj hc) ▸ hpos.le)
    have hno := mt better.mp hh
    simp only [hno,↓reduceIte] at hb
    exact ⟨fun hy' => by rw [ite_eq_left hy'] at hb; exact ((hz i).1.mpr hn).not_ge hb |>.elim,
      fun h => (hh h).elim⟩
  have hh := (G.switch_high s e M).mpr ⟨i,hc,hn⟩
  rw [ite_eq_left (better.mpr hh)] at hb
  refine ⟨fun _ => hh,fun _ => ?_⟩
  by_contra hno
  rw [ite_eq_right hno] at hb
  exact ((hz i).2.mpr hn).not_ge hb

theorem color (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i))
    {y : Joint A s} (hy : 0 < (joint x).mass y) :
    G.destination ⟨s,y⟩ ∈ X ↔ (G.switchRow s e M).One X := by
  have hmy : Sigma.mk s y ∈ (G.switchRow s e M).acts :=
    (G.switch_acts _ _ _).mpr ⟨_,fun j => hx.2 _ _ (supported_coord hy j),rfl⟩
  unfold Switching.Row.One
  split
  · next hh =>
    refine ⟨fun ht => ⟨_,hmy,ht⟩,?_⟩
    rintro ⟨p,hp,ht⟩
    exact (r.preferred hx hv hz hy hp (iff_of_true ht hh)).mpr hh
  · next hh =>
    refine ⟨fun ht p hp => ?_,fun h => h _ hmy⟩
    by_contra hn
    exact hh ((r.preferred hx hv hz hy hp (iff_of_false hn hh)).mp ht)

theorem output (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) :
    G.output v x = if (G.switchRow s e M).One X then z₁ else z₀ := by
  funext i
  rw [Game.output,transition_mean]
  refine ((joint x).congr_support (g := fun _ =>
    (if (G.switchRow s e M).One X then z₁ else z₀) i) ?_).trans (Law.const _ _)
  intro y hy
  have hh := r.deterministic (z := y) (fun j => hx.2 _ _ (supported_coord hy j))
  refine ((G.move s y).congr_support (g := fun _ =>
    (if (G.switchRow s e M).One X then z₁ else z₀) i) ?_).trans (Law.const _ _)
  intro t ht
  rw [Law.mass_one_unique _ hh.2 ht,hv _ hh.1]
  simp only [r.color hx hv hz hy]

#print axioms output
end Block.Rect
end UE.Game
