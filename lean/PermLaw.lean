import Defs

open scoped BigOperators
namespace GL
noncomputable section

/-- A uniform permutation hits a fixed set with its density. Distinct input
points have nonpositive covariance for this hit indicator. -/
theorem permLaw : PermLaw := by
  intro X _ _ _ B
  let p := (B.card : ℚ) / Fintype.card X
  -- For every permutation, averaging over all inputs gives exactly p.
  have hrow (π : Equiv.Perm X) : (𝔼 z, ind (π z ∈ B)) = p := by
    calc
      _ = 𝔼 z, ind (z ∈ B) := Fintype.expect_equiv π _ _ (fun _ => rfl)
      _ = p := by
        rw [Fintype.expect_eq_sum_div_card]
        have hind (z : X) : ind (z ∈ B) = if z ∈ B then (1 : ℚ) else 0 := by
          by_cases hz : z ∈ B <;> simp [ind, hz]
        simp [hind, p]
  -- Precomposing with the swap of x and z preserves the uniform measure.
  have hpoint (x : X) : (𝔼 π : Equiv.Perm X, ind (π x ∈ B)) = p := by
    calc
      _ = 𝔼 z : X, 𝔼 π : Equiv.Perm X, ind (π z ∈ B) := by
        refine (Fintype.expect_const (ι := X) _).symm.trans ?_
        refine Finset.expect_congr rfl fun z _ => ?_
        refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap x z)) _ _ fun π => ?_
        simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      _ = p := by
        rw [Finset.expect_comm]
        simp_rw [hrow]
        exact Fintype.expect_const _
  refine ⟨hpoint, ?_⟩
  intro x y hxy
  -- All off-diagonal terms are equal, and the diagonal can only be larger.
  -- Averaging the second input over *all* points thus gives an upper bound.
  calc
    _ ≤ 𝔼 z : X, 𝔼 π : Equiv.Perm X, ind (π x ∈ B) * ind (π z ∈ B) := by
      refine Finset.le_expect Finset.univ_nonempty fun z _ => ?_
      by_cases hxz : x = z
      · subst z
        refine Finset.expect_le_expect fun π _ => ?_
        by_cases hx : π x ∈ B <;> by_cases hy : π y ∈ B <;> simp [ind, hx, hy]
      · refine le_of_eq (Fintype.expect_equiv (Equiv.mulRight (Equiv.swap y z)) _ _
          fun π => ?_)
        simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hxy hxz]
    _ = p * p := by
      rw [Finset.expect_comm]
      simp_rw [← Finset.mul_expect, hrow]
      rw [← Finset.expect_mul, hpoint]

end
end GL
