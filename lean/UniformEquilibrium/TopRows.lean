import UniformEquilibrium.TopRobust
import UniformEquilibrium.TopBias

/-! Local input from the zero-set argument at a fixed positive cutoff.
The index is used only via Robust. Weighted losses and the density
comparison are imposed locally at the selected zero sets. -/
noncomputable section
namespace UE.Game.Top
open Finset Filter Topology UE.Discounted UE.Game.Occupation UE.Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

def Near {s : S} (g : Score A s) (x : Mix A s) (a : ℝ) :=
  ∀ i d, 0 < (x i).mass d → ∀ u, g x i u ≤ g x i d + a

def TiltBound (G : Game A) (C : Finset S) {s : S} (x y : Mix A s) (K : ℝ) :=
  ∀ (f : Joint A s → ℝ) (B : ℝ), 0 ≤ B → (∀ a, |f a| ≤ B) →
    |(joint y).mean f - (joint x).mean f| ≤ K * B * hazard G C x

structure Family (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) where
  common : ∀ s ∈ C, m s = c
  bounded : ∀ i, |c i| ≤ G.B
  g : ∀ s, Score A s
  Z : ∀ s, Set (Mix A s)
  safe : ∀ s ∈ C, ∀ x ∈ Z s, Good G m C 0 s x
  tilt : ∀ s, Mix A s → I → Mix A s
  continuous : ∀ s i, Continuous (fun x => tilt s x i)
  own : ∀ s ∈ C, ∀ x i, tilt s x i i = x i
  dominates : ∀ s ∈ C, ∀ x i d, (play i (tilt s x i) d).mean
    (fun z => (G.move s z).mean fun t => m t i) - c i ≤ g s x i d
  l : I → ℝ
  pos : ∀ i, 0 < l i
  d : ℝ
  dpos : 0 < d
  a : ℝ
  apos : 0 < a
  K : ℝ
  nonneg : 0 ≤ K
  localTest : ∀ s ∈ C, ∀ x ∈ Z s, ∀ᶠ y in 𝓝 x,
    (∀ i, TiltBound G C y (tilt s y i) K) ∧
    (Near (g s) y a → ∑ i, l i * (y i).mean (g s y i) ≤ -d * hazard G C y)

structure Rows (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S)
    extends Family G m c C where
  stable : Robust C g Z
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SafeEdge G m C) s t

namespace Rows
variable (R : Rows G m c C)

def U (e : ℝ) (s : S) : Set (Mix A s) := {y |
  hazard G C y ≤ e ∧
  (∀ i d, (play i y d).mean (fun z => (G.move s z).mean fun t => m t i) ≤ m s i + e) ∧
  (∀ i, TiltBound G C y (R.tilt s y i) R.K) ∧
  (Near (R.g s) y R.a →
    ∑ i, R.l i * (y i).mean (R.g s y i) ≤ -R.d * hazard G C y)}

theorem neighborhood {e : ℝ} (he : 0 < e) (s : S) (hs : s ∈ C) (x : Mix A s)
    (hx : x ∈ R.Z s) : R.U e s ∈ 𝓝 x := by
  have good := R.safe s hs x hx
  have hv : Continuous (fun y : Mix A s => hazard G C y) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  have small := (hv.tendsto x).eventually
    (ge_mem_nhds (show hazard G C x < e by rw [hazard_zero good.2]; exact he))
  have dev : ∀ᶠ y in 𝓝 x, ∀ i d, (play i y d).mean
      (fun z => (G.move s z).mean fun t => m t i) ≤ m s i + e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    let f := fun z => (G.move s z).mean fun t => m t i
    exact ((continuous_play_mean i f d).tendsto x).eventually
      (ge_mem_nhds ((good.1 i d).trans_lt (add_lt_add_right he _)))
  exact small.and (dev.and (R.localTest s hs x hx))

variable [∀ s i, Nonempty (A s i)]
variable (r : S)

def shift (n : ℕ) (X : Table A) (s : S) (i : I) (d : A s i) :=
  (play i (R.tilt s (X s) i) d).mean
    (adjustment G c m s i (rate G C r c n X i))

theorem shift_cont (hm : Converges G m) (n : ℕ) (s : S) (i : I) (d : A s i) :
    Continuous (fun X => R.shift r n X s i d) := by
  unfold shift Law.mean
  refine continuous_finsetSum univ fun z _ => Continuous.mul ?_ ?_
  · let t := fun X : Table A => Function.update (R.tilt s (X s) i) i (Discounted.pure d)
    have ht : Continuous t :=
      ((R.continuous s i).comp (continuous_apply s)).update i continuous_const
    change Continuous (fun X => ∏ j, (t X j).mass (z j))
    exact continuous_finsetProd _ fun j _ =>
      (continuous_mass _).comp ((continuous_apply j).comp ht)
  · change Continuous (fun X => adjustment G c m s i (rate G C r c n X i) z)
    unfold adjustment Law.mean
    refine Continuous.add (continuous_finsetSum _ fun t _ => continuous_const.mul ?_)
      ((rate_cont _ _ _ _ _ _).mul continuous_const)
    exact (bias_cont G m hm i t).comp (rate_cont _ _ _ _ _ _)

def Optimal (n : ℕ) (X : Table A) (s : S) :=
  ∀ i, Best (X s i) (fun d => R.g s (X s) i d + R.shift r n X s i d)

theorem near {n : ℕ} {X : Table A} {s : S} (ho : R.Optimal r n X s)
    (hsmall : ∀ i d, |R.shift r n X s i d| ≤ R.a / 2) :
    Near (R.g s) (X s) R.a := by
  intro i d hd u
  linarith only [ho i d hd u,(abs_le.mp (hsmall i d)).2,(abs_le.mp (hsmall i u)).1]

theorem fixed (hm : Converges G m) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Table A, ∀ s ∈ C,
      X s ∈ R.U e s ∧ R.Optimal r n X s ∧ Near (R.g s) (X s) R.a := by
  obtain ⟨η,hη,ok⟩ := R.stable (R.U e) (R.neighborhood he)
  let u := min η (R.a / 2)
  have hu : 0 < u := lt_min hη (half_pos R.apos)
  filter_upwards [adjustment_small G C r c m hm R.bounded (half_pos hu)] with n hn
  have hs (X : Table A) (s : S) (i : I) (d : A s i) : |R.shift r n X s i d| ≤ u :=
    (Law.bound _ (hn X s i)).trans_eq (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  obtain ⟨X,hX⟩ := ok (R.shift r n) (R.shift_cont r hm n)
    (fun X s i d => (hs X s i d).trans (min_le_left _ _))
  exact ⟨X,fun s h => ⟨(hX s h).1,(hX s h).2,R.near r (hX s h).2
    (fun i d => (hs X s i d).trans (min_le_right _ _))⟩⟩

theorem corrected (hm : Converges G m) {n : ℕ} {X : Table A} {s : S} (hs : s ∈ C)
    (ho : R.Optimal r n X s) (i : I) :
    (1+rate G C r c n X i) * bias G m i (rate G C r c n X i) s ≤
      (X s i).mean (R.g s (X s) i) + (joint (R.tilt s (X s) i)).mean
      (adjustment G c m s i (rate G C r c n X i)) := by
  obtain ⟨d,hd⟩ := comparison G c m hm s (R.common s hs) i _
    (rate_nonneg G C r c n X i) (R.tilt s (X s) i)
  refine hd.trans ((add_le_add_left (R.dominates s hs (X s) i d) _).trans ?_)
  rw [disintegrate i,R.own s hs (X s) i, ← Law.add]
  exact (best_iff _ _).mp (ho i) d

#print axioms fixed
#print axioms corrected
end Rows
end UE.Game.Top
