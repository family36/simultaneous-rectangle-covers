import Defs
import Mathlib.Data.Nat.Choose.Basic

/- Interfaces for the intermediate estimates in §3. -/
open scoped BigOperators
namespace GL
noncomputable section

def avoidPr {X : Type} [Fintype X] [DecidableEq X] (S B : Finset X) : ℚ :=
  𝔼 π : Equiv.Perm X, ind (∀ x ∈ S, π x ∉ B)

def NoReplacement : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (S B : Finset X),
    avoidPr S B =
      (Nat.choose (Fintype.card X - B.card) S.card : ℚ) /
        Nat.choose (Fintype.card X) S.card ∧
    avoidPr S B ≤ (1 - (B.card : ℚ) / Fintype.card X) ^ S.card

def CoinAverage : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (A : Finset X) (s : ℚ),
    (𝔼 c : X → Fin 4, s ^ (A.filter (fun a => c a = 0)).card) =
      (3/4 + s/4) ^ A.card

def MissChain : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (A B : Finset X),
    A.Nonempty → B.Nonempty →
    (𝔼 ω : Sample X, ind (¬ Hits ω.1 (dom ω) A B)) ≤
      (1 - (B.card : ℚ)/(4 * Fintype.card X)) ^ A.card ∧
    (1 - (B.card : ℚ)/(4 * Fintype.card X)) ^ A.card ≤
      4 * (Fintype.card X : ℚ) / (A.card * (B.card : ℚ))

end
end GL
