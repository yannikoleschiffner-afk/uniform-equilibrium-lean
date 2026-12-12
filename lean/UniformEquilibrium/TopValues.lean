import UniformEquilibrium.TopOccupation
import UniformEquilibrium.TopBottom
import UniformEquilibrium.VariationPunishment

/-! The two uniform guarantees identify the discounted limit even when
the punishment values come from another construction. -/
noncomputable section
namespace UE.Game
open Filter Topology Discounted
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m z : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem Floor.le_cap (hf : G.Floor m) (hc : G.Cap z) (s : S) (i : I) : m s i ≤ z s i := by
  by_contra! h
  let e := (m s i - z s i) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨σ,hσ⟩ := hc s i e he
  obtain ⟨τ,hd,hτ⟩ := hf s i e he σ
  obtain ⟨n,lo,hi⟩ := (hτ.and hσ).exists
  have upper := hi τ hd
  dsimp only [e] at upper lo
  linarith

variable [∀ s i, Nonempty (A s i)]
theorem Floor.converges (hf : G.Floor m) (hc : G.Cap m) : Top.Converges G m := by
  obtain ⟨v,hv,lv,t,_⟩ := punishment G
  have eq : m = v := funext fun s => funext fun i =>
    le_antisymm (hf.le_cap hv s i) (lv.le_cap hc s i)
  rw [eq]
  exact t

namespace Top.Family
variable (F : Family G m c C)

theorem solve (hf : G.Floor m) (hc : G.Cap m) (hn : C.Nonempty)
    (stable : Robust C F.g F.Z) (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    ∃ s ∈ C, G.Statewise s := by
  obtain ⟨B,hB⟩ := F.bottom hn
  obtain ⟨R⟩ := F.rows hB stable compact
  obtain ⟨s,hs⟩ := hB.1
  exact ⟨s,hB.2.1 hs,R.statewise (hf.converges hc) hc s hs⟩

#print axioms solve
end Top.Family
end UE.Game
