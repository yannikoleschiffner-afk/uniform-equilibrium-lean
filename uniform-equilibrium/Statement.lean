import UniformEquilibrium

/-!
A second specification of Theorem 1.1.

Everything down to the divider is stated using finite tables and real
probabilities. The proof below the divider translates the statement to
the library and checks that expected rewards agree at every date.
-/

noncomputable section
namespace Paper

abbrev Lottery (T : Type) [Fintype T] :=
  {p : T → ℝ // (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1}

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

abbrev Move (s : S) := ∀ i, A s i
abbrev Past := List (Σ s, Move A s)
abbrev Behavior (i : I) := Past A → (s : S) → Lottery (A s i)
abbrev Plan := ∀ i, Behavior A i

variable {A}
variable (P : ∀ s, Move A s → S → ℝ) (r : ∀ s, Move A s → I → ℝ)

/-- The current state is public. The most recent completed stage comes
first in the list. The first reward is at date zero. -/
def expected (σ : Plan A) (i : I) : ℕ → Past A → S → ℝ
  | 0, h, s => ∑ a : Move A s, (∏ j, (σ j h s).val (a j)) * r s a i
  | n+1, h, s => ∑ a : Move A s, (∏ j, (σ j h s).val (a j)) *
      ∑ t, P s a t * expected σ i n (⟨s,a⟩ :: h) t

def average (s : S) (σ : Plan A) (i : I) (n : ℕ) :=
  (∑ k ∈ Finset.range n, expected P r σ i k [] s) / (n : ℝ)

def discounted (s : S) (σ : Plan A) (i : I) (q : ℝ) :=
  ∑' k : ℕ, q * (1-q)^k * expected P r σ i k [] s

def Statement : Prop :=
  ∃ v : S → I → ℝ, (∀ s i, |v s i| ≤ 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Plan A) (N : ℕ) (q₀ : ℝ),
    0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧ ∀ s,
      (∀ n ≥ N, ∀ i, |average P r s σ i n - v s i| ≤ ε ∧
        ∀ τ : Behavior A i, average P r s (Function.update σ i τ) i n ≤
          average P r s σ i n + ε) ∧
      (∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ i, |discounted P r s σ i q - v s i| ≤ ε ∧
        ∀ τ : Behavior A i, discounted P r s (Function.update σ i τ) i q ≤
          discounted P r s σ i q + ε)

-- ---------------------------------------------------------------------

def decode (σ : UE.Profile A) : Plan A :=
  fun i h s => ⟨(σ i h s).mass,(σ i h s).pos,(σ i h s).total⟩

def encode {i : I} (τ : Behavior A i) : UE.Strategy A i :=
  fun h s => ⟨(τ h s).val,(τ h s).property.1,(τ h s).property.2⟩

omit [Fintype I] [Fintype S] in
theorem replace (σ : UE.Profile A) (i : I) (τ : Behavior A i) :
    decode (Function.update σ i (encode τ)) = Function.update (decode σ) i τ := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    funext h s
    apply Subtype.ext
    simp only [decode, Function.update_self, encode]
  rw [Function.update_of_ne hj]
  funext h s
  apply Subtype.ext
  simp only [decode, Function.update_of_ne hj]

theorem earnings (G : UE.Game A) (σ : UE.Profile A) (i : I)
    (n : ℕ) (h : Past A) (s : S) :
    expected (fun u a => (G.move u a).mass) G.reward (decode σ) i n h s =
      G.stage σ i n h s := by
  induction n generalizing h s with
  | zero => rw [expected,UE.Game.stage]; rfl
  | succ n ih =>
    rw [expected,UE.Game.stage]
    simp only [ih]
    rfl

theorem transfer (G : UE.Game A) (s : S) (σ : UE.Profile A) (i : I) :
    average (fun u a => (G.move u a).mass) G.reward s (decode σ) i =
        UE.avg (G.stream s σ i) ∧
    discounted (fun u a => (G.move u a).mass) G.reward s (decode σ) i =
        UE.disc (G.stream s σ i) := by
  constructor <;> funext n <;> simp only [average,discounted,earnings,UE.avg,UE.disc,UE.Game.stream]

theorem uniform [∀ s i, Nonempty (A s i)]
    (hp : ∀ s a t, 0 ≤ P s a t) (ht : ∀ s a, ∑ t, P s a t = 1)
    (hr : ∀ s a i, |r s a i| ≤ 1) : Statement P r := by
  let G : UE.Game A := ⟨fun s a => ⟨P s a,hp s a,ht s a⟩,r,1,zero_le_one,hr⟩
  obtain ⟨v,hv,solution⟩ := G.uniform_equilibrium (R := 1) hr
  refine ⟨v,hv,fun ε he => ?_⟩
  obtain ⟨σ,N,q₀,hN,hq,hl,ok⟩ := solution ε he
  refine ⟨decode σ,N,q₀,hN,hq,hl,fun s => ?_⟩
  have ave (ρ : UE.Profile A) (i : I) :
      average P r s (decode ρ) i = UE.avg (G.stream s ρ i) := (transfer G s ρ i).1
  have disc (ρ : UE.Profile A) (i : I) :
      discounted P r s (decode ρ) i = UE.disc (G.stream s ρ i) := (transfer G s ρ i).2
  constructor
  · intro n hn i
    rw [ave]
    refine ⟨((ok s).1 n hn i).1,fun τ => ?_⟩
    rw [← replace,ave]
    exact ((ok s).1 n hn i).2 (encode τ)
  intro q hq hq' i
  rw [disc]
  refine ⟨((ok s).2 q hq hq' i).1,fun τ => ?_⟩
  rw [← replace,disc]
  exact ((ok s).2 q hq hq' i).2 (encode τ)

#print axioms Paper.uniform
end Paper
