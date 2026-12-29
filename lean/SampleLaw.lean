import Defs

/- For §3 the sample consists of a permutation and a uniform four-valued
   function. Conditioning on the permutation also covers the right endpoints. -/
open scoped BigOperators
namespace GL
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Relabel the four outcomes at exactly one point. -/
private def relabel (x : X) (c : Fin 4) : Equiv.Perm (X → Fin 4) :=
  Equiv.piCongrRight fun y => if y = x then Equiv.swap 0 c else Equiv.refl _

/-- The event at x has probability 1/4 even with a weight invariant under
    changes of the outcome at x. -/
private lemma coinMean (x : X) (w : (X → Fin 4) → ℚ)
    (hw : ∀ c f, w (relabel x c f) = w f) :
    (𝔼 f : X → Fin 4, ind (f x = 0) * w f) = 1/4 * 𝔼 f, w f := by
  have same (c : Fin 4) :
      (𝔼 f : X → Fin 4, ind (f x = c) * w f) =
      (𝔼 f : X → Fin 4, ind (f x = 0) * w f) := by
    refine Fintype.expect_equiv (relabel x c) _ _ fun f => ?_
    have ht : relabel x c f x = 0 ↔ f x = c := by
      change (if x = x then Equiv.swap 0 c else Equiv.refl _) (f x) = 0 ↔ _
      rw [ite_eq_left rfl, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    rw [hw, ht]
  have avg (d : Fin 4) : (𝔼 c : Fin 4, ind (d = c)) = 1/4 := by
    have h (c : Fin 4) : ind (d = c) = if d = c then 1 else 0 := by
      by_cases hd : d = c <;> simp [ind, hd]
    rw [Fintype.expect_eq_sum_div_card]
    simp [h]
  calc
    _ = 𝔼 c : Fin 4, 𝔼 f : X → Fin 4, ind (f x = c) * w f := by
      simp_rw [same, Fintype.expect_const]
    _ = _ := by
      rw [Finset.expect_comm, Finset.mul_expect]
      refine Finset.expect_congr rfl fun f _ => ?_
      rw [← Finset.expect_mul, avg]

private lemma coinOne (x : X) : (𝔼 f : X → Fin 4, ind (f x = 0)) = 1/4 := by
  simpa only [Fintype.expect_const, mul_one] using
    coinMean x (fun _ => 1) (fun _ _ => rfl)

private lemma coinPair {x y : X} (hxy : x ≠ y) :
    (𝔼 f : X → Fin 4, ind (f x = 0) * ind (f y = 0)) = 1/4 * (1/4) := by
  rw [coinMean x (fun f => ind (f y = 0)) ?_, coinOne]
  intro c f
  have ht : relabel x c f y = f y := by
    change (if y = x then Equiv.swap 0 c else Equiv.refl _) (f y) = f y
    rw [ite_eq_right hxy.symm, Equiv.refl_apply]
  rw [ht]

private lemma indAnd (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [ind, hp, hq]

private lemma sampleMean (g : Sample X → ℚ) :
    (𝔼 ω, g ω) = 𝔼 π : Equiv.Perm X, 𝔼 f : X → Fin 4, g (π, f) :=
  Finset.expect_product Finset.univ Finset.univ g

/-- For a fixed permutation, r identifies the edge corresponding to each
    endpoint. Keeping those edges multiplies the marginal probability by 1/4
    and preserves the pairwise upper bound. -/
private lemma thin (r : Equiv.Perm X → Equiv.Perm X)
    {P : X → Equiv.Perm X → Prop} {p : ℚ} (hp : Marginals P p) :
    Marginals (fun x (ω : Sample X) => ω.2 (r ω.1 x) = 0 ∧ P x ω.1) (1/4 * p) := by
  constructor
  · intro x
    rw [sampleMean]
    simp_rw [indAnd, ← Finset.expect_mul, coinOne]
    rw [← Finset.mul_expect, hp.1]
  · intro x y hxy
    rw [sampleMean]
    calc
      _ = 𝔼 π : Equiv.Perm X, 1/4 * (1/4) * (ind (P x π) * ind (P y π)) := by
        refine Finset.expect_congr rfl fun π _ => ?_
        simp_rw [indAnd, mul_mul_mul_comm _ (ind (P x π)) _ (ind (P y π))]
        rw [← Finset.expect_mul, coinPair ((r π).injective.ne hxy)]
      _ ≤ _ := by
        rw [← Finset.mul_expect, mul_mul_mul_comm (1/4 : ℚ) p (1/4) p]
        exact mul_le_mul_of_nonneg_left (hp.2 x y hxy) (by norm_num)

private lemma endpoints (r : Equiv.Perm X → Equiv.Perm X) :
    Marginals (fun x (ω : Sample X) => ω.2 (r ω.1 x) = 0) (1/4) := by
  have hall : Marginals (fun (_ : X) (_ : Equiv.Perm X) => True) 1 := by
    constructor
    · intro x
      simp [ind]
    · intro x y _
      simp [ind]
  simpa only [and_true, mul_one] using thin r hall

omit [DecidableEq X] in
private lemma memDomain (ω : Sample X) (x : X) : x ∈ dom ω ↔ ω.2 x = 0 := by
  simp [dom]

private lemma memRange (ω : Sample X) (y : X) :
    y ∈ (dom ω).image ω.1 ↔ ω.2 (ω.1.symm y) = 0 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [Equiv.symm_apply_apply] using (memDomain ω x).mp hx
  · intro hy
    exact ⟨ω.1.symm y, (memDomain ω _).mpr hy, ω.1.apply_symm_apply y⟩

theorem sampleLaw : PermLaw → SampleLaw := by
  intro hπ X _ _ _
  refine ⟨?_, ?_, ?_⟩
  · simpa only [memDomain, Equiv.refl_apply] using endpoints (fun _ => Equiv.refl X)
  · simpa only [memRange] using endpoints (X := X) (fun π => π.symm)
  · intro B
    have hp : (B.card : ℚ) / (4 * Fintype.card X) =
        1/4 * ((B.card : ℚ) / Fintype.card X) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simpa only [memDomain, Equiv.refl_apply, hp] using
      thin (fun _ => Equiv.refl X) (hπ B)

end
end GL
