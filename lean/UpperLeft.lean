import UpperDefs
import Mathlib.Algebra.Field.Basic

namespace GL

/-- Label a line of direction `(1, t i, 0)` by its intersection with the plane
where the first coordinate is zero. -/
theorem leftCode {X F : Type} [Fintype X] [Field F] [Fintype F]
    (d : ℕ) (e : X ↪ F × F × F) (t : Fin (d+1) ↪ F) :
    ∃ f : Fin (d+1) → X → F × F,
      (∀ i v, (pts fun x => f i x = v).card ≤ Fintype.card F) ∧
      ∀ x y, x ≠ y → (pts fun i => f i x = f i y).card ≤ 1 := by
  let f (i : Fin (d+1)) (x : X) := ((e x).2.1 - t i * (e x).1, (e x).2.2)
  -- The first coordinate parametrizes each line injectively.
  have recover {i : Fin (d+1)} {x y : X} (h : f i x = f i y)
      (ha : (e x).1 = (e y).1) : x = y := by
    obtain ⟨hb, hc⟩ := Prod.mk.inj h
    rw [ha] at hb
    exact e.injective (Prod.ext ha (Prod.ext (sub_left_inj.mp hb) hc))
  refine ⟨f, ?_, ?_⟩
  · intro i v
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun x => (e x).1)
    · exact fun _ _ => Finset.mem_univ _
    · intro x hx y hy
      exact recover ((mem_pts.mp hx).trans (mem_pts.mp hy).symm)
  · intro x y hxy
    -- A common label gives the slope equation without any division.
    have slope (i : Fin (d+1)) (h : f i x = f i y) :
        t i * ((e x).1 - (e y).1) = (e x).2.1 - (e y).2.1 := by
      rw [mul_sub]
      exact (sub_eq_sub_iff_sub_eq_sub.mp (Prod.mk.inj h).1).symm
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    rw [mem_pts] at hi hj
    have ha : (e x).1 ≠ (e y).1 := fun h => hxy (recover hi h)
    apply t.injective
    exact mul_right_cancel₀ (sub_ne_zero.mpr ha) ((slope i hi).trans (slope j hj).symm)

end GL
