import UniformEquilibrium.BlockExit

/-! An action that stays in the pending set can be included at positive
probability in a nearby product. Along a zero coordinate of a descent
direction such an action must be the player's unique prescribed action. -/
noncomputable section
namespace UE.Game
open Finset Filter Topology Discounted Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

theorem Stays.mix_one (h : G.Stays H x) (a : Joint A s) (i : I)
    (hi : G.Stays H (Function.update x i (Discounted.pure (a i)))) (n : ℕ) :
    G.Stays H (tremble x a {i} n) := by
  intro t ht
  by_contra hn
  have sp := tremble_split x a ∅ n i (notMem_empty _) (fun z => (G.move s z).mass t)
  have he (y : Mix A s) : tremble y a ∅ n = y := by funext j; simp [tremble]
  have zero {y : Mix A s} (hh : G.Stays H y) :
      (joint y).mean (fun z => (G.move s z).mass t) = 0 := by
    simpa only [hn, ↓reduceIte, transition] using hh.zero_exit t
  rw [he, he, force_one, zero h, zero hi, mul_zero, mul_zero, add_zero] at sp
  exact ht.ne' sp

omit [Fintype S] in
theorem law_one {T : Type} [Fintype T] {p : Law T} {d : T} (h : p.mass d = 1) :
    p = Discounted.pure d := by
  apply mass_injective
  funext z
  by_cases e : z = d
  · subst z
    simp [Discounted.pure, h]
  have hz : p.mass z = 0 :=
    le_antisymm (le_of_not_gt fun hp => e (p.mass_one_unique h hp)) (p.pos _)
  simp [Discounted.pure, e, hz]

theorem MinimalExit.changed (h : G.MinimalExit C x a J q ρ) (i : I) (hi : i ∈ J) :
    x i ≠ Discounted.pure (a i) := by
  intro eq
  have hf : force x a (J.erase i) = force x a J := by
    funext j
    by_cases ne : j = i
    · subst j
      simp [force, eq, hi]
    simp [force, ne]
  have hs := h.stay _ (erase_ssubset hi)
  rw [hf] at hs
  obtain ⟨t, ht⟩ := ρ.some_mass
  exact (mul_pos h.positive ht).ne ((hs.zero_exit t).symm.trans (h.exit t))

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem unique_safe (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} (hi : e i = 0) {d : A s i}
    (hd : G.Stays H (Function.update x i (Discounted.pure d))) : x i = Discounted.pure d := by
  obtain ⟨z, _⟩ := (joint x).some_mass
  let a : Joint A s := Function.update z i d
  have eq : a i = d := Function.update_self _ _ _
  have stay' : G.Stays H (Function.update x i (Discounted.pure (a i))) := by rwa [eq]
  obtain ⟨n, pn, sn⟩ := ((eventually_gt_atTop 0).and
    (B.near_safe hx stay a {i})).exists
  have ad : G.Admits D.m w (3*η) H (tremble x a {i} n) :=
    ⟨stay.mix_one a i stay' n, sn⟩
  have hp : 0 < (tremble x a {i} n i).mass d := by
    simpa [tremble, eq] using blend_pos (x i) (a i) n
  have hm := B.region.zero_coordinate hs ⟨B.close hs ad, ad.2⟩ down i hi d hp
  simp only [tremble, mem_singleton, ↓reduceIte, eq, blend, Discounted.pure, mul_one] at hm
  have pn' : 0 < (n : ℝ) := by exact_mod_cast pn
  field_simp at hm
  exact law_one (mul_left_cancel₀ pn'.ne' (show (n:ℝ) * (x i).mass d = (n:ℝ) * 1 by linarith))

theorem nonsingleton_unchanged (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    {i : I} (hi : e i = 0) (different : J ≠ {i}) : i ∉ J := by
  intro hJ
  have sub : ({i} : Finset I) ⊂ J :=
    ⟨singleton_subset_iff.mpr hJ, fun he => different (Subset.antisymm he (singleton_subset_iff.mpr hJ))⟩
  have st := (ex.stay _ sub).mono B.sub
  rw [force_one] at st
  exact ex.changed i hJ (B.unique_safe hs hx stay down hi st)

theorem stay_pure (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} (hi : e i = 0) :
    ∃ d : A s i, x i = Discounted.pure d ∧
      ∀ z, z ≠ d → G.ordinary s D.m x i z < w i + η := by
  obtain ⟨d,hd⟩ := (x i).some_mass
  have he := law_one (B.region.zero_coordinate hs (B.safe hs hx stay) down i hi d hd)
  refine ⟨d, he, fun z hz => B.strict_cap hx stay i z ?_⟩
  intro st
  have eq := he.symm.trans (B.unique_safe hs hx stay down hi st)
  have h1 := congrArg (fun p : Law (A s i) => p.mass z) eq
  simp [Discounted.pure, hz] at h1

#print axioms stay_pure
end Block
end UE.Game
