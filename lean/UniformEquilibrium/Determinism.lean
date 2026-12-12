import UniformEquilibrium.NoLottery

/-! A saddle rules out independent randomization in two distinct
coordinates, and even in one coordinate wherever the negative direction
vanishes. Conditional on the public action the next state is deterministic. -/
noncomputable section
namespace UE
open Finset
open scoped Classical
namespace Law
variable {T : Type} [Fintype T]

def centered (p : Law T) (v t : T) : ℝ := (if t = v then 1 else 0) - p.mass v

theorem centered_mean (p : Law T) (v : T) : p.mean (p.centered v) = 0 := by
  unfold centered
  rw [sub, const]
  simp [mean]

theorem mass_one_unique (p : Law T) {t v : T} (ht : p.mass t = 1) (hv : 0 < p.mass v) :
    v = t := by
  have he := p.at_ceiling (f := fun z => if z = t then 1 else 0) (a := 1)
    (by simp [mean, ht]) (fun z _ => by split <;> norm_num) v hv
  split at he
  · assumption
  · norm_num at he

end Law
namespace Game
open Discounted Occupation
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}

omit [Fintype S] in
theorem independent_product (x : Mix A s) (f : ∀ i, A s i → ℝ) :
    (joint x).mean (fun a => ∏ i, f i (a i)) = ∏ i, (x i).mean (f i) := by
  simp only [joint, Law.mean, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (x i).mass a * f i a)).symm

theorem Region.deterministic (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3*η) C x) (h : Down D η V s w e)
    (a : Joint A s) (pa : 0 < (joint x).mass a) (t : S) (pt : 0 < (G.move s a).mass t) :
    (G.move s a).mass t = 1 := by
  have eq := R.freeze hs hx h (fun b => (G.move s b).centered t)
    (fun i d _ _ => by simp only [Law.centered_mean, Law.const]) a pa t pt
  simp only [Law.centered, ↓reduceIte] at eq
  linarith

theorem Region.no_product (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3*η) C x) (h : Down D η V s w e)
    (J : Finset I) (cover : ∀ i, e i ≠ 0 → ∃ j ∈ J, j ≠ i)
    (a : Joint A s) (pa : 0 < (joint x).mass a) :
    ∃ j ∈ J, (x j).mass (a j) = 1 := by
  let f : ∀ i, A s i → ℝ := fun i d =>
    if i ∈ J then (x i).centered (a i) d else 1
  let Z := fun (b : Joint A s) (_ : S) => ∏ i, f i (b i)
  have hc (i) (d : A s i) (_ : 0 < (x i).mass d) (he : e i ≠ 0) :
      (play i x d).mean (fun b => (G.move s b).mean (Z b)) = 0 := by
    obtain ⟨j, hj, hj'⟩ := cover i he
    simp only [Z, Law.const, play, independent_product _ f]
    apply prod_eq_zero (mem_univ j)
    rw [Function.update_of_ne hj']
    simpa only [f, hj, ↓reduceIte] using (x j).centered_mean (a j)
  obtain ⟨t, pt⟩ := (G.move s a).some_mass
  have zero := R.freeze hs hx h Z hc a pa t pt
  obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp zero
  by_cases mem : j ∈ J
  · simp only [f, mem, ↓reduceIte, Law.centered] at hj
    exact ⟨j, mem, by linarith⟩
  simp [f, mem] at hj

theorem Region.zero_coordinate (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3*η) C x) (h : Down D η V s w e)
    (i : I) (hi : e i = 0) (d : A s i) (hd : 0 < (x i).mass d) :
    (x i).mass d = 1 := by
  obtain ⟨a, ha⟩ := (joint x).some_mass
  obtain ⟨j, hj, hm⟩ := R.no_product hs hx h {i}
    (fun k hk => ⟨i, mem_singleton_self _, fun he => hk (he ▸ hi)⟩) a ha
  have eq := mem_singleton.mp hj
  subst j
  rw [(x i).mass_one_unique hm hd]
  exact hm

theorem Region.one_controller (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3*η) C x) (h : Down D η V s w e)
    {i j : I} (hne : i ≠ j) (d : A s i) (b : A s j) (hd : 0 < (x i).mass d)
    (hb : 0 < (x j).mass b) : (x i).mass d = 1 ∨ (x j).mass b = 1 := by
  obtain ⟨a, ha⟩ := (joint x).some_mass
  have cover (k) (_ : e k ≠ 0) : ∃ r ∈ ({i,j} : Finset I), r ≠ k := by
    by_cases hk : k = j
    · exact ⟨i, by simp, hk.symm ▸ hne⟩
    exact ⟨j, by simp, Ne.symm hk⟩
  obtain ⟨k, hk, hm⟩ := R.no_product hs hx h {i,j} cover a ha
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · left
    rwa [(x k).mass_one_unique hm hd]
  right
  rwa [(x k).mass_one_unique hm hb]

#print axioms Region.one_controller
end Game
end UE
