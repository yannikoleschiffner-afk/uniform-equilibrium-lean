import UniformEquilibrium.NestedTransfer

/-!
Several contractions at a single height can be treated together.
If a unilateral change reaches only the deleted states, some old
recipient records a strict loss. This assertion survives a further cut.
-/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

variable {H : Finset S} {κ : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem outside_antitone (h : B ⊆ C) : outside C ≤ outside B := by
  intro t
  by_cases ht : t ∈ B
  · simp [outside,ht,h ht]
  simp only [outside,ht,↓reduceIte]
  split <;> norm_num

theorem adm_parent (h : B ⊆ C) (hx : G.Admits m α η B x) : G.Admits m α η C x :=
  ⟨hx.1.mono h,hx.2⟩

theorem neutral_stay (bot : Bottom (G.Edge m α κ C) C B)
    (lt : η < κ) (hs : s ∈ B) (hx : G.Admits m α η C x) : G.Stays B x :=
  fun t ht => bot.2.2.1 s hs t
    ⟨bot.2.1 hs,x,⟨hx.1,fun i d => (hx.2 i d).trans (add_le_add_right lt.le _)⟩,ht⟩

theorem Ready.neutral (h : L.Ready G m η α C g)
    (bot : Bottom (G.Edge m α κ C) C B) (lt : η < κ) : L.Ready G m η α B g := by
  refine ⟨⟨?_,?_,?_,h.floor,h.limits⟩,h.sup,h.valid.neutral bot lt,
    fun k => (h.rates k).mono bot.2.1 le_rfl,h.gap⟩
  · exact fun i hi t ht => h.tight _ hi _ (bot.2.1 ht)
  · exact fun i t ht => h.vanish i _ (bot.2.1 ht)
  exact fun i t => ⟨(h.ray i t).1,(h.ray i t).2.trans (outside_antitone bot.2.1 t)⟩

theorem neutral_carries [∀ s i, Nonempty (A s i)] (h : L.Correct m η α C)
    (bot : Bottom (G.Edge m α κ C) C B) (lt : η < κ)
    (hs : s ∈ B) (carry : L.Carries G C s n) : L.Carries G B s n := by
  apply carry.transfer
  refine Eventually.of_forall fun r hr => ?_
  have eq : (L.game r hr).Z G C s = (L.game r hr).Z G B s := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hazard_zero (neutral_stay bot lt hs ((h.sound hr).safe hx))⟩,
      fun hx => ⟨hx.1,hazard_zero (Stays.mono (hazard_closed hx.2.le) bot.2.1)⟩⟩
  rw [Device.number,Device.number,eq]

theorem neutral_chance (bot : Bottom (G.Edge m α κ C) C B) (lt : η < κ)
    (hs : s ∈ B) (hx : G.Admits m α η B x) (k : I) (d : A s k)
    (hp : 0 < chance G B x k d) : 0 < chance G C x k d := by
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : a k = d := Function.update_self _ _ _
  have stay (K : Finset I) (hK : K ⊂ ({k} : Finset I)) : G.Stays B (force x a K) := by
    have hc := card_lt_card hK
    rw [card_singleton] at hc
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc))
    rw [eq,show force x a ∅ = x by funext j; simp [force]]
    exact hx.1
  obtain ⟨M,hM,bd⟩ := bottom_ratio bot lt
  have h := bd _ hs x (adm_parent bot.2.1 hx) a {k} stay
  rw [← chance_forced,← chance_forced,he] at h
  exact pos_of_mul_pos_right (hp.trans_le h) hM.le

structure Link (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (H C : Finset S) (g : ℝ) : Prop
    extends Ready L G m η α C g where
  subset : C ⊆ H
  sign : ∀ i ∈ L.book.members, ∀ t ∈ H, L.low i t ≤ 0
  strict : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ i d,
    0 < chance G C x i d → chance G H x i d = 0 →
    ∃ j ∈ L.book.members, (G.response x i d).mean (L.low j) < 0

theorem Ready.refl (h : L.Ready G m η α C g) : L.Link G m η α C C g :=
  ⟨h,Subset.refl _,fun i _ t ht => (h.vanish i t ht).1.le,
    fun _ _ _ _ _ _ hp hz => (hp.ne' hz).elim⟩

theorem Link.neutral (h : L.Link G m η α H C g)
    (bot : Bottom (G.Edge m α κ C) C B) (lt : η < κ) : L.Link G m η α H B g :=
  ⟨h.toReady.neutral bot lt,bot.2.1.trans h.subset,h.sign,fun s hs x hx i d hp =>
    h.strict s (bot.2.1 hs) x (adm_parent bot.2.1 hx) i d (neutral_chance bot lt hs hx i d hp)⟩

theorem Link.add (h : L.Link G m η α H C g)
    (cut : L.Cut G m η α C B g k) (hc : ∀ t ∈ H, m t k ≤ α k + η) :
    (L.add C k (delta m η α k)).Link G m η α H B g := by
  have hn (t : S) (ht : t ∈ H) : delta m η α k t ≤ 0 := by
    unfold delta
    linarith only [hc t ht]
  refine ⟨cut.ready,cut.sub.trans h.subset,?_,?_⟩
  · intro j hj t ht
    by_cases he : j = k
    · subst j
      simpa only [Scheme.add,replace,Function.update_self] using hn t ht
    simpa only [Scheme.add,replace,Function.update_of_ne he] using
      h.sign j ((mem_insert.mp hj).resolve_left he) t ht
  intro s hs x hx i d hp hz
  by_cases small : 0 < chance G C x i d
  · obtain ⟨j,hj,hneg⟩ := h.strict _ (cut.sub hs) x (adm_parent cut.sub hx) i d small hz
    refine ⟨j,mem_insert_of_mem hj,?_⟩
    have he : j ≠ k := fun he => cut.free (he ▸ hj)
    simpa only [Scheme.add,replace,Function.update_of_ne he] using hneg
  refine ⟨k,mem_insert_self _ _,?_⟩
  simp only [Scheme.add,replace,Function.update_self]
  have st : G.Stays C (Function.update x i (Discounted.pure d)) := hazard_closed (le_of_not_gt small)
  by_contra! hle
  have zero := (G.response x i d).at_ceiling hle (fun t ht => hn t (h.subset (st t ht)))
  apply hp.ne'
  apply hazard_zero
  intro t ht
  by_contra hb
  exact (cut.negative t (st t ht) hb).ne (zero t ht)

#print axioms Link.add
#print axioms neutral_carries
end Scheme
end UE.Game.Nested
