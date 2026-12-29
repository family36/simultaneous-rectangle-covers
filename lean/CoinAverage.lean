import ExactDefs

open scoped BigOperators
namespace GL
noncomputable section

-- Distributing the product of sums enumerates every four-valued function once.
private lemma mean_product {X : Type} [Fintype X] [DecidableEq X] (w : X → Fin 4 → ℚ) :
    (𝔼 c : X → Fin 4, ∏ x, w x (c x)) = ∏ x, 𝔼 d : Fin 4, w x d := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib,
    Fintype.prod_sum (κ := fun _ : X => Fin 4) w, Fintype.card_pi, Nat.cast_prod]

private lemma mean_coin (s : ℚ) :
    (𝔼 d : Fin 4, if d = 0 then s else 1) = 3/4 + s/4 := by
  have expand (d : Fin 4) :
      (if d = 0 then s else 1) = (if d = 0 then s - 1 else 0) + 1 := by
    split <;> simp
  simp [Fintype.expect_eq_sum_div_card, expand, Finset.sum_add_distrib]
  ring

/-- Probability generating function for the number of retained points of A. -/
theorem coinAverage : CoinAverage := by
  intro X _ _ A s
  let w (x : X) (d : Fin 4) := if x ∈ A then (if d = 0 then s else 1) else 1
  calc
    _ = 𝔼 c : X → Fin 4, ∏ x, w x (c x) := by
      refine Finset.expect_congr rfl fun c _ => ?_
      unfold w
      rw [Fintype.prod_ite_mem, ← Finset.prod_filter, Finset.prod_const]
    _ = ∏ x, 𝔼 d : Fin 4, w x d := mean_product w
    _ = ∏ x : X, if x ∈ A then 3/4 + s/4 else 1 := by
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A <;> simp [w, hx, mean_coin]
    _ = _ := by rw [Fintype.prod_ite_mem, Finset.prod_const]

end
end GL
