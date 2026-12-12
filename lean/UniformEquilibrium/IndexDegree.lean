import QuittingGames.Brouwer.Deg

/-! A small import boundary for the continuous Brouwer degree constructed
in this repository. Only the degree and its three proved rules are exposed. -/
noncomputable section
namespace UE.Index

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def degree (f : Vec n → Vec n) (Ω : Set (Vec n)) : ℝ := QG.Brouwer.deg f Ω

theorem normalization (Ω : Set (Vec n)) (y : Vec n)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hy : y ∈ Ω) :
    degree (fun z => z - y) Ω = 1 :=
  QG.Brouwer.deg_normalization Ω y ho hb hy

theorem additivity (f : Vec n → Vec n) (Ω Ω₁ Ω₂ : Set (Vec n))
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : ContinuousOn f (closure Ω))
    (ho₁ : IsOpen Ω₁) (ho₂ : IsOpen Ω₂) (hs₁ : Ω₁ ⊆ Ω) (hs₂ : Ω₂ ⊆ Ω) (hd : Disjoint Ω₁ Ω₂)
    (hz : ∀ z ∈ closure Ω \ (Ω₁ ∪ Ω₂), f z ≠ 0) :
    degree f Ω = degree f Ω₁ + degree f Ω₂ :=
  QG.Brouwer.deg_additivity f Ω Ω₁ Ω₂ ho hb hc ho₁ ho₂ hs₁ hs₂ hd hz

theorem homotopy (h : ℝ → Vec n → Vec n) (Ω : Set (Vec n))
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : ContinuousOn (fun q : ℝ × Vec n => h q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier Ω, h t z ≠ 0) :
    degree (h 0) Ω = degree (h 1) Ω :=
  QG.Brouwer.deg_homotopy h Ω ho hb hc hz

end UE.Index
