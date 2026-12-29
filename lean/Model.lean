import Defs

open scoped BigOperators
namespace GL
noncomputable section

/-- Both shores use the same numbering type `X`.
The family `C` may contain arbitrary relations in addition to the graphs of
permutations. No degree bound is assumed or used. -/
theorem model (ho : Obstruct) {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (C : Set (X → X → Prop)) (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop)
    (hn : 2 ≤ Fintype.card X)
    (hc : ∀ π : Equiv.Perm X, (fun a b => π a = b) ∈ C)
    (hr : ∀ R ∈ C, ∀ x y, ¬ R x y ↔ ∃ i j, L x i ∧ M R i j ∧ U y j)
    (k : ℕ) (hk : max (Fintype.card I) (Fintype.card J) ≤ k) :
    (Fintype.card X)^2 < (8*k)^3 := by
  classical
  -- An accepted pair of marks must be safe on its entire rectangle.
  have safe : ∀ R ∈ C, ∀ i j, M R i j → ∀ a b, L a i → U b j → ¬ R a b := by
    intro R hR i j hm a b ha hb
    exact (hr R hR a b).mpr ⟨i, j, ha, hm, hb⟩
  let A : I → Finset X := fun i => Finset.univ.filter (fun x => L x i)
  let B : J → Finset X := fun j => Finset.univ.filter (fun y => U y j)
  -- Completeness on the identity graph gives coverage on each shore.
  have hid := hr _ (hc (Equiv.refl X))
  have coverL : ∀ x, ∃ i, x ∈ A i := by
    intro x
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hn x
    obtain ⟨i, _, hxi, _, _⟩ := (hid x y).mp hy.symm
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
  have coverU : ∀ y, ∃ j, y ∈ B j := by
    intro y
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hn y
    obtain ⟨_, j, _, _, hyj⟩ := (hid x y).mp hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩⟩
  -- The obstructing graph meets even the rectangle of a completeness witness.
  apply lt_of_not_ge
  intro hsmall
  obtain ⟨hi, hj⟩ := max_le_iff.mp hk
  obtain ⟨x, y, π, hxy, hit⟩ := ho A B k hn hsmall hi hj coverL coverU
  obtain ⟨i, j, hxi, hm, hyj⟩ := (hr _ (hc π) x y).mp hxy
  have ha : x ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
  have hb : y ∈ B j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩
  obtain ⟨a, ha', hb'⟩ := hit i j ha hb
  exact safe _ (hc π) i j hm a (π a)
    (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 rfl

/-- The same lower bound at the actual maximum of the two mark counts. -/
theorem modelWidth (ho : Obstruct) {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (C : Set (X → X → Prop)) (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop)
    (hn : 2 ≤ Fintype.card X)
    (hc : ∀ π : Equiv.Perm X, (fun a b => π a = b) ∈ C)
    (hr : ∀ R ∈ C, ∀ x y, ¬ R x y ↔ ∃ i j, L x i ∧ M R i j ∧ U y j) :
    (Fintype.card X)^2 < (8 * max (Fintype.card I) (Fintype.card J))^3 :=
  model ho C L M U hn hc hr _ le_rfl

end
end GL
