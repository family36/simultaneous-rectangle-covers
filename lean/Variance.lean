import Defs

open scoped BigOperators
namespace GL
noncomputable section

variable {X Ω : Type} [Fintype Ω] [Nonempty Ω] {f : X → Ω → Prop} {p : ℚ}

private lemma ind_mul_self (P : Prop) : ind P * ind P = ind P := by
  by_cases h : P <;> simp [ind, h]

-- Each off-diagonal covariance is nonpositive. The diagonal is exact.
private lemma covariance_le [DecidableEq X] (hm : Marginals f p) (x y : X) :
    (𝔼 ω, (ind (f x ω) - p) * (ind (f y ω) - p)) ≤
      if x = y then p * (1 - p) else 0 := by
  calc
    _ = (𝔼 ω, ind (f x ω) * ind (f y ω)) - p * p := by
      simp only [sub_mul, mul_sub, Finset.expect_sub_distrib, ← Finset.expect_mul,
        ← Finset.mul_expect, Fintype.expect_const, hm.1]
      ring
    _ ≤ _ := by
      by_cases h : x = y
      · subst y
        simp [ind_mul_self, hm.1, mul_sub]
      · rw [ite_eq_right h]
        exact sub_nonpos.mpr (hm.2 x y h)

private lemma secondMoment_le (A : Finset X) (hm : Marginals f p) :
    (𝔼 ω, ((∑ x ∈ A, ind (f x ω)) - (A.card : ℚ) * p) ^ 2) ≤
      (A.card : ℚ) * p * (1 - p) := by
  classical
  calc
    _ = (𝔼 ω, (∑ x ∈ A, (ind (f x ω) - p)) ^ 2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ A, ∑ y ∈ A, 𝔼 ω, (ind (f x ω) - p) * (ind (f y ω) - p) := by
      simp only [sq, Finset.sum_mul_sum, Finset.expect_sum_comm]
    _ ≤ ∑ _x ∈ A, p * (1 - p) := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ ≤ ∑ y ∈ A, if x = y then p * (1 - p) else 0 :=
          Finset.sum_le_sum (fun y _ => covariance_le hm x y)
        _ = _ := by simp [hx]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Chebyshev bound for a finite sum of indicators satisfying the given pairwise bounds. -/
theorem deviation : Deviation := by
  intro X Ω _ _ A f p δ g hm hδ hg
  rw [le_div_iff₀ (pow_pos hδ 2), Finset.expect_mul]
  refine le_trans ?_ (secondMoment_le A hm)
  apply Finset.expect_le_expect
  intro ω _
  by_cases h : g ω
  · rw [show ind (g ω) = 1 by simp [ind, h], one_mul]
    exact hg ω h
  · rw [show ind (g ω) = 0 by simp [ind, h], zero_mul]
    exact sq_nonneg _

end
end GL
