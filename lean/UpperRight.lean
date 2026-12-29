import UpperDefs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace GL

variable {G : Type} [Field G]

private def quadratic (p : G × G × G) (z : G) : G :=
  p.1 + p.2.1 * z + p.2.2 * z^2

private theorem secant_eq {p q : G × G × G} {s t : G} (hst : s ≠ t)
    (hs : quadratic p s = quadratic q s) (ht : quadratic p t = quadratic q t) :
    p.2.1 + p.2.2 * (s + t) = q.2.1 + q.2.2 * (s + t) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
  calc
    _ = quadratic p s - quadratic p t := by unfold quadratic; ring
    _ = quadratic q s - quadratic q t := by rw [hs, ht]
    _ = _ := by unfold quadratic; ring

/-- Only differences of distinct evaluation points need to be cancelled. -/
private theorem quadratic_ext {p q : G × G × G} {s t u : G}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hs : quadratic p s = quadratic q s) (ht : quadratic p t = quadratic q t)
    (hu : quadratic p u = quadratic q u) : p = q := by
  have h₁ := secant_eq hst hs ht
  have h₂ := secant_eq hsu hs hu
  have hc : p.2.2 = q.2.2 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr htu)
    calc
      _ = (p.2.1 + p.2.2 * (s + t)) - (p.2.1 + p.2.2 * (s + u)) := by ring
      _ = (q.2.1 + q.2.2 * (s + t)) - (q.2.1 + q.2.2 * (s + u)) := by rw [h₁, h₂]
      _ = _ := by ring
  rw [hc] at h₁
  have hb := add_right_cancel h₁
  unfold quadratic at hs
  rw [hb, hc] at hs
  exact Prod.ext (add_right_cancel (add_right_cancel hs)) (Prod.ext hb hc)

/-- Distinct terminals agree on at most two evaluations of their coefficient triples. -/
theorem rightCode {X G : Type} [Fintype X] [Field G] [Fintype G]
    (e : X ↪ G × G × G) :
    ∃ g : G → X → G, ∀ x y, x ≠ y → (pts fun z => g z x = g z y).card ≤ 2 := by
  refine ⟨fun z x => quadratic (e x) z, ?_⟩
  intro x y hxy
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ := Finset.two_lt_card_iff.mp h
  simp only [mem_pts] at hs ht hu
  exact hxy (e.injective (quadratic_ext hst hsu htu hs ht hu))

#print axioms rightCode

end GL
