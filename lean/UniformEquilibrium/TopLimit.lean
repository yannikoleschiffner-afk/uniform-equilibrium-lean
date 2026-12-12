import UniformEquilibrium.OccupationSafe

/-! Compact passage from approximate stationary prescriptions to an
invariant occupation of independent products. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

abbrev Table (A : S → I → Type) [∀ s i, Fintype (A s i)] := ∀ s, Mix A s

def reward (G : Game A) (X : Table A) (i : I) (s : S) :=
  (joint (X s)).mean (fun a => G.reward s a i)

def next (G : Game A) (X : Table A) (f : S → ℝ) (s : S) :=
  (transition G (X s)).mean f

def outside (C : Finset S) (t : S) : ℝ := if t ∈ C then 0 else 1

def hazard (G : Game A) (C : Finset S) {s : S} (x : Mix A s) :=
  (transition G x).mean (outside C)

theorem reward_bound (G : Game A) (X : Table A) (i : I) (s : S) :
    |reward G X i s| ≤ G.B := Law.bound _ fun a => G.bounded _ a i

theorem hazard_nonneg {s : S} (x : Mix A s) : 0 ≤ hazard G C x :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

theorem hazard_closed {s : S} {x : Mix A s} (h : hazard G C x ≤ 0) :
    ∀ t, 0 < (transition G x).mass t → t ∈ C := by
  intro t ht
  by_contra hn
  have cmp (u : S) (_ : u ∈ univ) :
      0 ≤ (transition G x).mass u * outside C u :=
    mul_nonneg ((transition G x).pos _) (by unfold outside; split <;> norm_num)
  have bd := (single_le_sum cmp (mem_univ t)).trans h
  simp [outside,hn,ht.not_ge] at bd

theorem hazard_zero {s : S} {x : Mix A s}
    (h : ∀ t, 0 < (transition G x).mass t → t ∈ C) : hazard G C x = 0 := by
  unfold hazard
  exact (Law.congr_support _ (fun t ht => ite_eq_left (h t ht))).trans (Law.const _ _)

structure Approx (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (C : Finset S) (X : Table A) (π : Law S) (e : ℝ) : Prop where
  support : ∀ s, 0 < π.mass s → s ∈ C
  exit : ∀ s ∈ C, hazard G C (X s) ≤ e
  pure : ∀ s ∈ C, ∀ i d, (play i (X s) d).mean
    (fun a => (G.move s a).mean (fun t => m t i)) ≤ m s i + e
  balance : ∀ (f : S → ℝ) (R : ℝ), 0 ≤ R → (∀ t, |f t| ≤ R) →
    |π.mean (next G X f) - π.mean f| ≤ R * e
  pay : ∀ i, c i ≤ π.mean (reward G X i) + e

def single (π : Law S) : Law (S × Unit) where
  mass p := π.mass p.1
  pos p := π.pos p.1
  total := by simp [Fintype.sum_prod_type,π.total]

theorem single_mean (π : Law S) (f : S → ℝ) :
    (single π).mean (fun p => f p.1) = π.mean f := by
  simp [single,Law.mean,Fintype.sum_prod_type]

theorem exact_occupation (X : Table A) (π : Law S)
    (hc : ∀ s ∈ C, m s = c)
    (hg : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SafeEdge G m C) s t)
    (h : Approx G m c C X π 0) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  let b := fun i => π.mean (reward G X i)
  have hb (i : I) : c i ≤ b i := by simpa [b] using h.pay i
  refine ⟨b,hb,⟨{
    x := fun s _ => X s
    μ := single π
    support := fun p hp => by
      have hs := h.support p.1 hp
      exact ⟨hs,h.pure p.1 hs,hazard_closed (h.exit p.1 hs)⟩
    invariant := fun f => by
      let R := ∑ t, |f t|
      have hR : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
      have bound (t : S) : |f t| ≤ R := single_le_sum (f := fun u => |f u|)
        (fun _ _ => abs_nonneg _) (mem_univ t)
      have bal := h.balance f R hR bound
      rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at bal
      exact (single_mean π (next G X f)).trans (bal.trans (single_mean π f).symm)
    reward := fun i => single_mean π (reward G X i)
    floor := fun s hs i => by rw [hc s hs]; exact hb i
    connect := hg
  }⟩⟩

theorem cont_reward (i : I) (s : S) :
    Continuous (fun X : Table A => reward G X i s) :=
  (continuous_joint_mean (fun a => G.reward s a i)).comp (continuous_apply s)

theorem cont_next (f : S → ℝ) (s : S) :
    Continuous (fun X : Table A => next G X f s) := by
  simp only [next, transition_mean]
  exact (continuous_joint_mean _).comp (continuous_apply s)

theorem cont_mean {T : Type} [TopologicalSpace T] (f : T → S → ℝ)
    (h : ∀ s, Continuous (fun x => f x s)) :
    Continuous (fun p : T × Law S => p.2.mean (f p.1)) :=
  continuous_finsetSum _ fun s _ =>
    ((continuous_mass s).comp continuous_snd).mul ((h s).comp continuous_fst)

local instance {T : Type} [Fintype T] : FirstCountableTopology (Law T) :=
  (show IsInducing (Law.mass (T := T)) from ⟨rfl⟩).firstCountableTopology

theorem limit (h : ∀ e : ℝ, 0 < e → ∃ X π, Approx G m c C X π e) :
    ∃ X π, Approx G m c C X π 0 := by
  let e (n : ℕ) := 1 / ((n : ℝ)+1)
  have pe : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have tend : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose X π hx using fun n => h (e n) (pe n)
  let p := fun n => (X n,π n)
  obtain ⟨⟨Y,ν⟩,_,φ,hφ,t⟩ := isCompact_univ.tendsto_subseq
    (fun n => Set.mem_univ (p n))
  have hz := tend.comp hφ.tendsto_atTop
  have tx := continuous_fst.continuousAt.tendsto.comp t
  refine ⟨Y,ν,?_⟩
  constructor
  · intro s hs
    have hh := ((((continuous_mass s).comp continuous_snd).tendsto (Y,ν)).comp t)
    obtain ⟨n,hn⟩ := (hh.eventually (lt_mem_nhds hs)).exists
    exact (hx (φ n)).support s hn
  · intro s hs
    exact le_of_tendsto_of_tendsto' (((cont_next (G := G) (outside C) s).tendsto Y).comp tx)
      hz (fun n => (hx (φ n)).exit s hs)
  · intro s hs i d
    let f := fun a => (G.move s a).mean fun u => m u i
    have hv := ((continuous_play_mean i f d).tendsto (Y s)).comp
      (((continuous_apply s).tendsto Y).comp tx)
    exact le_of_tendsto_of_tendsto' hv (hz.const_add (m s i))
      (fun n => (hx (φ n)).pure s hs i d)
  · intro f R hR hb
    have hl := ((cont_mean (next G · f) (cont_next f)).tendsto (Y,ν)).comp t
    have hr := ((cont_mean (fun _ : Table A => f) (fun _ => continuous_const)).tendsto (Y,ν)).comp t
    exact le_of_tendsto_of_tendsto' (hl.sub hr).abs (hz.const_mul R)
      (fun n => (hx (φ n)).balance f R hR hb)
  · intro i
    have hv := ((cont_mean (fun x => reward G x i) (cont_reward i)).tendsto (Y,ν)).comp t
    exact ge_of_tendsto' (hv.add hz) (fun n => (hx (φ n)).pay i)

#print axioms limit
end UE.Game.Top
