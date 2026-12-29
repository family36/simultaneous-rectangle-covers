import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/- Common definitions for the lower bound. All Props below are definitions. -/
open scoped BigOperators
namespace GL
noncomputable section

def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

def mass {X I : Type} [Fintype I] (A : I → Finset X) : ℚ :=
  ∑ i, (1 : ℚ) / (A i).card

def Hits {X : Type} (π : Equiv.Perm X) (D A B : Finset X) : Prop :=
  ∃ a ∈ D, a ∈ A ∧ π a ∈ B

def missing {X I J : Type} [Fintype I] [Fintype J]
    (π : Equiv.Perm X) (D : Finset X) (A : I → Finset X) (B : J → Finset X) :
    Finset (I × J) := by
  classical
  exact Finset.univ.filter fun p : I × J => ¬ Hits π D (A p.1) (B p.2)

abbrev Sample (X : Type) := Equiv.Perm X × (X → Fin 4)

def dom {X : Type} [Fintype X] (ω : Sample X) : Finset X :=
  Finset.univ.filter (fun a => ω.2 a = 0)

def Marginals {X Ω : Type} [Fintype Ω] (f : X → Ω → Prop) (p : ℚ) : Prop :=
  (∀ x, (𝔼 ω, ind (f x ω)) = p) ∧
  ∀ x y, x ≠ y → (𝔼 ω, ind (f x ω) * ind (f y ω)) ≤ p * p

def PermLaw : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (B : Finset X),
    Marginals (fun (x : X) (π : Equiv.Perm X) => π x ∈ B)
      ((B.card : ℚ) / Fintype.card X)

def SampleLaw : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X],
    Marginals (fun (x : X) (ω : Sample X) => x ∈ dom ω) (1/4) ∧
    Marginals (fun (y : X) (ω : Sample X) => y ∈ (dom ω).image ω.1) (1/4) ∧
    ∀ B : Finset X, Marginals (fun (x : X) (ω : Sample X) => x ∈ dom ω ∧ ω.1 x ∈ B)
      ((B.card : ℚ) / (4 * Fintype.card X))

def Deviation : Prop :=
  ∀ {X Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Finset X)
    (f : X → Ω → Prop) (p δ : ℚ) (g : Ω → Prop),
    Marginals f p → 0 < δ →
    (∀ ω, g ω → δ ^ 2 ≤ ((∑ x ∈ A, ind (f x ω)) - (A.card : ℚ) * p) ^ 2) →
    (𝔼 ω, ind (g ω)) ≤ (A.card : ℚ) * p * (1-p) / δ ^ 2

def TailBounds : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X],
    (∀ A : Finset X, A.Nonempty →
      (𝔼 ω : Sample X, ind (A.card ≤ 2 * (A ∩ dom ω).card)) ≤ 3 / (A.card : ℚ)) ∧
    (∀ B : Finset X, B.Nonempty →
      (𝔼 ω : Sample X, ind (B.card ≤ 2 * (B ∩ (dom ω).image ω.1).card)) ≤ 3 / (B.card : ℚ)) ∧
    ∀ A B : Finset X, A.Nonempty → B.Nonempty →
      (𝔼 ω : Sample X, ind (¬ Hits ω.1 (dom ω) A B)) ≤
        4 * (Fintype.card X : ℚ) / (A.card * (B.card : ℚ))

def Small {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (A : I → Finset X) (B : J → Finset X) : Prop :=
  3 * (mass A + mass B) +
    8 * (Fintype.card X : ℚ) * mass A * mass B * max (mass A) (mass B) < 1

def SeedBound : Prop :=
  ∀ {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty I] [Nonempty J] (A : I → Finset X) (B : J → Finset X),
    (∀ i, (A i).Nonempty) → (∀ j, (B j).Nonempty) → Small A B →
    ∃ (π : Equiv.Perm X) (D : Finset X),
      (∀ i, (missing π D A B).card < (A i \ D).card) ∧
       ∀ j, (missing π D A B).card < (B j \ D.image π).card

def HitBound : Prop :=
  ∀ {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty I] [Nonempty J] (A : I → Finset X) (B : J → Finset X),
    (∀ i, (A i).Nonempty) → (∀ j, (B j).Nonempty) → Small A B →
    ∃ (π : Equiv.Perm X) (D : Finset X),
      (∀ i j, Hits π D (A i) (B j)) ∧
      (∀ i, (A i \ D).Nonempty) ∧ ∀ j, (B j \ D.image π).Nonempty

def Obstruct : Prop :=
  ∀ {X I J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
    (A : I → Finset X) (B : J → Finset X) (k : ℕ),
    2 ≤ Fintype.card X → (8*k)^3 ≤ (Fintype.card X)^2 →
    Fintype.card I ≤ k → Fintype.card J ≤ k →
    (∀ x, ∃ i, x ∈ A i) → (∀ y, ∃ j, y ∈ B j) →
    ∃ (x y : X) (π : Equiv.Perm X), π x ≠ y ∧
      ∀ i j, x ∈ A i → y ∈ B j → ∃ a ∈ A i, π a ∈ B j

end
end GL
