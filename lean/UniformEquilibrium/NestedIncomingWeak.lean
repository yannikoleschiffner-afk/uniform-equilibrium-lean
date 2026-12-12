import UniformEquilibrium.NestedIncoming
import UniformEquilibrium.IndexSaddleCount

/-! Compactness at vanishing cutoffs. The cutoff comparison passes to
the limit even when the limiting action never leaves the contact scope. -/
noncomputable section
namespace UE.Game.Nested
open Finset Filter Topology Discounted Occupation Index UE.Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

variable {r : ℝ} {M : ∀ i, Finset (A s i)}

def Scheme.Accumulates (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) (x : Mix A s) :=
  ∃ᶠ q : ℝ × Mix A s in 𝓝 (0,x), ∃ hr, q.2 ∈ (L.game q.1 hr).Z G C s

namespace Incoming
variable (h : Incoming D η U α C L scope label y)
include h

theorem upper (hx : G.Stays C x) (hr : 0 < r) {i : I} {d : A s i}
    (hd : r ≤ chance G (scope i) x i d) :
    (L.game r hr).score G s x i d = (G.response x i d).mean (L.high i) := by
  rw [Device.score,(h.ok.sound hr).untilted hx]
  have hi : (L.game r hr).risk G x i d = chance G (scope i) x i d := by
    change (G.response x i d).mean (L.ray i) = _
    rw [h.ray]
    rfl
  have he : ramp ((L.game r hr).r / 2) ((L.game r hr).risk G x i d) = 1 := by
    rw [hi]
    exact ramp_one (half_pos hr) (by change 2 * (r/2) ≤ _; rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  apply Law.congr_support
  intro t _
  rw [Device.inc,he,interp_one]
  rfl

theorem lower (hx : G.Stays C x) (hr : 0 < r) {i : I} {d : A s i}
    (hd : chance G (scope i) x i d ≤ 0) :
    (L.game r hr).score G s x i d = (G.response x i d).mean (L.low i) := by
  rw [Device.score,(h.ok.sound hr).untilted hx]
  have hi : (L.game r hr).risk G x i d = chance G (scope i) x i d := by
    change (G.response x i d).mean (L.ray i) = _
    rw [h.ray]
    rfl
  have he : ramp ((L.game r hr).r / 2) ((L.game r hr).risk G x i d) = 0 := by
    rw [hi]
    exact ramp_zero (half_pos hr) (hd.trans (half_pos hr).le)
  apply Law.congr_support
  intro t _
  rw [Device.inc,he,interp_zero]
  rfl

theorem safe (hx : L.Accumulates G C s x) : G.Admits D.m α η C x := by
  refine (compact_admits (G := G) (w := α) (η := η) (C := C) D.m s).isClosed.mem_of_frequently_of_tendsto
    (f := Prod.snd) (hx.mono ?_) (continuous_snd.tendsto _)
  rintro q ⟨hr,hz⟩
  exact (h.ok.sound hr).safe hz

theorem weak (hx : L.Accumulates G C s x) (i : I) (d : A s i) :
    (G.response x i d).mean (L.high i) ≤ 0 := by
  rcases le_or_gt (chance G (scope i) x i d) 0 with hz | hp
  · exact (zero_off (f := L.high i) (fun t ht => by rw [h.high,ite_eq_left ht]) (hazard_closed hz)).le
  have hc : Continuous (fun z : Mix A s => (G.response z i d).mean (L.high i)) :=
    cont_mean (cont_response G continuous_id i d) (fun _ => continuous_const)
  have he : ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x), q.1 < chance G (scope i) q.2 i d :=
    (isOpen_lt continuous_fst ((chance_cont i d).comp continuous_snd)).mem_nhds hp
  refine le_of_tendsto_of_tendsto_of_frequently
    ((hc.comp continuous_snd).tendsto (0,x)) tendsto_const_nhds ((hx.and_eventually he).mono ?_)
  rintro q ⟨⟨hr,hz⟩,hq⟩
  exact (h.upper ((h.ok.sound hr).safe hz).1 hr hq.le).symm.le.trans ((h.ok.sound hr).nonpos hz i d)

end Incoming

variable {J : Finset (∀ i, Finset (A s i))}

theorem Scheme.cover (hw : ∀ M ∈ J, Saddle.Wall G C s M)
    (hl : ∀ x, L.Accumulates G C s x → ∃ M ∈ J, x ∈ rectangle M) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ hr, ∀ z ∈ (L.game r hr).Z G C s, ∃ M ∈ J, z ∈ rectangle M := by
  have hf : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ (Set.univ : Set (Mix A s)), ∀ hr,
      z ∈ (L.game r hr).Z G C s → ∃ M ∈ J, z ∈ rectangle M := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro x _
    by_cases hx : L.Accumulates G C s x
    · obtain ⟨M,hm,hM⟩ := hl x hx
      filter_upwards [(continuous_snd.tendsto ((0:ℝ),x)).eventually ((hw M hm).confined hM)]
        with q hq hr hz
      exact ⟨M,hm,hq hz.2⟩
    filter_upwards [not_frequently.mp hx] with q hq hr hz
    exact (hq ⟨hr,hz⟩).elim
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with r hr h z hz
  exact hr z (Set.mem_univ _) h hz

#print axioms Incoming.weak
#print axioms Scheme.cover
end UE.Game.Nested
