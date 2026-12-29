import Mathlib.Data.Fintype.Card

namespace GL

/-- All terminals satisfying the predicate, with no decidability hypothesis. -/
noncomputable def pts {X : Type} [Fintype X] (P : X → Prop) : Finset X := by
  classical
  exact Finset.univ.filter P

@[simp] theorem mem_pts {X : Type} [Fintype X] {x : X} {P : X → Prop} :
    x ∈ pts P ↔ P x := by
  classical
  simp [pts]

/-- Both shores are numbered by X. Count outgoing and incoming forbidden edges. -/
def Degree {X : Type} [Fintype X] (R : X → X → Prop) (d : ℕ) : Prop :=
  (∀ x, (pts (R x)).card ≤ d) ∧ (∀ y, (pts fun x => R x y).card ≤ d)

/-- The three tests are fixed before the relation and terminals are given. -/
def Correct {X I J : Type} (C : Set (X → X → Prop)) (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop) : Prop :=
  ∀ R ∈ C, ∀ x y, ¬ R x y ↔ ∃ i j, L x i ∧ M R i j ∧ U y j

/-- A single rule realizes both bounds simultaneously. -/
def Fits (X : Type) [Fintype X] (C : Set (X → X → Prop)) (l r : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ L : X → Fin a → Prop,
    ∃ M : (X → X → Prop) → Fin a → Fin b → Prop, ∃ U : X → Fin b → Prop,
      a ≤ l ∧ b ≤ r ∧ Correct C L M U

def TwoPow (q : ℕ) : Prop := ∃ e : ℕ, q = 2^e

def SmallQ (n d q : ℕ) : Prop :=
  TwoPow q ∧ n ≤ q^3 ∧ d+1 ≤ q ∧
    ∀ m, TwoPow m → n ≤ m^3 → d+1 ≤ m → q ≤ m

def LargeQ (d q Q : ℕ) : Prop :=
  TwoPow Q ∧ 2*d*q < Q ∧ ∀ m, TwoPow m → 2*d*q < m → Q ≤ m

def widthCap (d q Q : ℕ) : ℕ := max ((d+1)*q^2) (Q^2)

end GL
