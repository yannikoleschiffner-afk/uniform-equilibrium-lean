import UniformEquilibrium.BranchSeed
import UniformEquilibrium.NestedRates
import UniformEquilibrium.NestedNearby
import UniformEquilibrium.AllocationPlan

/-! Initial contact data at a simultaneous birth. The ordinary scores
use one common increment for each player. On the active floors their
lower bounds can then be moved to the punishment increments. -/
noncomputable section
namespace UE.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse UE.Game.Top SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

/-- The initially tight players. -/
def members (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) : Finset I :=
  univ.filter (fun i => ∃ t ∈ C, w i = D.lo η t i)

def delta (C : Finset S) (w : I → ℝ) (v : S → I → ℝ) (i : I) (t : S) : ℝ :=
  if t ∈ C then 0 else v t i - w i

def scheme (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (v : S → I → ℝ)
    (F : (I → ℝ) → ℝ) (z : ℝ) : Scheme I S where
  book := Account.initial C (members D η C w) (seedWeights F w) (delta C w v)
  low i t := if i ∈ members D η C w then
    interp z (delta C w v i t) (D.lo η t i - w i) else delta C w v i t
  high := delta C w v
  ray _ := outside C
  row _ := seedWeights F w
  seed_nonneg := seedWeights_nonneg _ _
  row_nonneg _ := seedWeights_nonneg _ _
  diagonal _ := rfl

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem delta_zero (w : I → ℝ) (v : S → I → ℝ) (i : I) (t : S) (ht : t ∈ C) :
    delta C w v i t = 0 := by simp [delta,ht]

variable (B : Block D η c V H C b w u)
include B

theorem mem_iff (hs : s ∈ C) (i : I) :
    i ∈ members D η C w ↔ w i = D.lo η s i := by
  constructor
  · intro hi
    obtain ⟨t,ht,he⟩ := (mem_filter.mp hi).2
    exact B.shared_floor ht i he s hs
  exact fun h => mem_filter.mpr ⟨mem_univ _,s,hs,h⟩

theorem same_seed (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    seedWeights (V s₀) w = seedWeights (V s) w :=
  seedWeights_congr (B.agree hs₀ hs)

theorem support (hs : s ∈ C) (i : I) (h : seedWeights (V s) w i ≠ 0) :
    i ∈ members D η C w := by
  apply (mem_iff B hs i).mpr
  exact ((B.bounds hs).1 i).eq_or_lt.resolve_right
    (fun h' => h ((B.stat s (B.sub hs)).seed_zero h')) |>.symm

theorem supported (hs₀ : s₀ ∈ C) :
    (scheme D η C w v (V s₀) z).Supported := by
  intro i hi _
  exact by_contra (fun hn => hi (support B hs₀ i hn))

theorem delta_floor (hv : D.Inputs η v) (i : I) (t : S) :
    D.lo η t i - w i ≤ delta C w v i t := by
  unfold delta
  split
  · exact sub_nonpos.mpr ((B.bounds ‹_›).1 i)
  exact sub_le_sub ((hv.box B.land.small.1.le t i).1) le_rfl

theorem correct (hv : D.Inputs η v) (hz : z ∈ Set.Icc (0:ℝ) 1) (F : (I → ℝ) → ℝ) :
    (scheme D η C w v F z).Correct D.m η w C := by
  have tight (i : I) (hi : i ∈ members D η C w) (t : S) (ht : t ∈ C) :
      D.m t i = w i + η := by
    have he := (mem_iff B ht i).mp hi
    unfold Data.lo at he
    linarith only [he]
  have low (i : I) (t : S) :
      D.m t i - (w i + η) ≤ (scheme D η C w v F z).low i t ∧
        (scheme D η C w v F z).low i t ≤ delta C w v i t := by
    rw [show D.m t i - (w i + η) = D.lo η t i - w i by unfold Data.lo; ring]
    have hl := delta_floor B hv i t
    by_cases hi : i ∈ members D η C w
    · simp only [scheme,hi,↓reduceIte]
      exact ⟨le_interp hz hl le_rfl,interp_le hz le_rfl hl⟩
    simp only [scheme,hi,↓reduceIte]
    exact ⟨hl,le_rfl⟩
  refine ⟨tight,?_,fun _ _ => ⟨le_rfl,le_rfl⟩,low,
    fun i _ t => ⟨le_rfl,(low i t).2,le_rfl⟩⟩
  intro i t ht
  by_cases hi : i ∈ members D η C w
  · simp [scheme,delta,hi,ht,outside,← (mem_iff B ht i).mp hi,interp_self]
  simp [scheme,delta,hi,ht,outside]

theorem rates (hs₀ : s₀ ∈ C) (hv : D.Inputs η v)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (gap : SeedGap G D η V C w v b g) :
    (scheme D η C w v (V s₀) z).Rates G D.m η w C g := by
  let L := scheme D η C w v (V s₀) z
  have hc := correct B hv hz (V s₀)
  intro k s hs x hx d zero
  have eq : L.row k = seedWeights (V s) w := same_seed B hs₀ hs
  have he : L.changed k k = delta C w v k := Function.update_self _ _ _
  change ∑ i, L.row k i * (G.response x k d).mean (L.changed k i) ≤ _
  rw [eq]
  refine B.region.contact.seed_owner_bound (k := k) (d := d) (f := L.changed k)
    hs hv le_rfl (B.bounds hs).1 (B.stat s (B.sub hs)) rfl he ?_ ?_ hx ?_ ?_
  · intro i hi _ t ht
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.vanish i t ht).1
  · intro i hi _ t ht
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.floor i t).2.trans_eq (by simp [scheme,delta,ht])
  · rw [he]
    exact zero
  · rw [B.level s (B.sub hs)]
    exact gap

theorem valid (hs₀ : s₀ ∈ C) (hv : D.Inputs η v) (hg : 0 < g)
    (gap : SeedGap G D η V C w v b g) :
    (Account.initial C (members D η C w) (seedWeights (V s₀) w) (delta C w v)).Valid
      G D.m η w C := by
  obtain ⟨M,hM,hb⟩ := (scheme D η C w v (V s₀) 0).bounded
  refine Account.start (seedWeights_nonneg _ _) (fun i _ => delta_zero _ _ _)
    hM (fun i _ t => hb i t) ?_
  intro s hs x hx
  rw [same_seed B hs₀ hs]
  apply B.region.contact.joint_loss hs hv le_rfl (B.bounds hs).1 (B.stat s (B.sub hs))
    (support B hs) (fun i _ t ht => by simp [delta,ht]) hx _ hg
  rw [B.level s (B.sub hs)]
  exact gap

theorem ready (hs₀ : s₀ ∈ C) (hv : D.Inputs η v)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hg : 0 < g) (gap : SeedGap G D η V C w v b g) :
    (scheme D η C w v (V s₀) z).Ready G D.m η w C g :=
  ⟨correct B hv hz _,supported B hs₀,valid B hs₀ hv hg gap,rates B hs₀ hv hz gap,hg⟩

#print axioms ready
end UE.Game.Nested.Birth
