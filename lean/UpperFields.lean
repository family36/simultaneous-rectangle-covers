import UpperDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.GaloisField

namespace «GL»

/-- The size bound rules out exponent zero in the Galois field construction. -/
theorem finiteField (q : ℕ) (hp : TwoPow q) (hq : 2 ≤ q) :
    ∃ (F : Type) (_ : Field F) (h : Fintype F), @Fintype.card F h = q := by
  obtain ⟨e, rfl⟩ := hp
  have he : e ≠ 0 := by
    rintro rfl
    simp at hq
  let ft : Fintype (GaloisField 2 e) := Fintype.ofFinite _
  refine ⟨GaloisField 2 e, inferInstance, ft, ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 e he]

/-- A cardinality bound suffices to assign distinct triples to all terminals. -/
theorem cubeEmbed (X F : Type) [Fintype X] [Fintype F]
    (h : Fintype.card X ≤ (Fintype.card F)^3) : Nonempty (X ↪ F × F × F) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod, pow_succ, pow_zero, one_mul, mul_assoc] using h

end «GL»
