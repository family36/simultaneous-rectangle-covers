import ExactDefs

open scoped BigOperators
namespace GL
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

-- For a permutation already avoiding B on S, exactly |Bᶜ| inputs z
-- keep the event true on insert z S. Otherwise no z does.
private lemma avoidInsertSum (S B : Finset X) :
    (∑ z, avoidPr (insert z S) B) = ((Bᶜ).card : ℚ) * avoidPr S B := by
  unfold avoidPr
  rw [← Finset.expect_sum_comm, Finset.mul_expect]
  refine Finset.expect_congr rfl fun π _ => ?_
  by_cases h : ∀ x ∈ S, π x ∉ B
  · calc
      _ = ∑ z, if z ∈ Bᶜ then (1 : ℚ) else 0 := by
        refine Fintype.sum_equiv π _ _ fun z => ?_
        by_cases hz : π z ∈ B <;> simp [ind, hz]
        exact h
      _ = _ := by
        rw [show ind (∀ x ∈ S, π x ∉ B) = 1 from ite_eq_left h, mul_one]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · simp [ind, h]

-- All choices of the extra input outside S give the same probability.
private lemma avoidInsertSwap (S B : Finset X) {x y : X} (hx : x ∉ S) (hy : y ∉ S) :
    avoidPr (insert x S) B = avoidPr (insert y S) B := by
  refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap x y)) _ _ fun π => ?_
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Finset.forall_mem_insert,
    Equiv.swap_apply_right]
  congr 1
  apply propext
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  have hzx : z ≠ x := by rintro rfl; exact hx hz
  have hzy : z ≠ y := by rintro rfl; exact hy hz
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

-- Separate the |S| old inputs from the unused inputs in the sum.
private lemma avoidStep (S B : Finset X) {x : X} (hx : x ∉ S) :
    ((Fintype.card X : ℚ) - S.card) * avoidPr (insert x S) B =
      (((Fintype.card X - B.card : ℕ) : ℚ) - S.card) * avoidPr S B := by
  have h₁ : (∑ z ∈ S, avoidPr (insert z S) B) = (S.card : ℚ) * avoidPr S B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.insert_eq_of_mem hz]
  have h₂ : (∑ z ∈ Sᶜ, avoidPr (insert z S) B) =
      ((Sᶜ).card : ℚ) * avoidPr (insert x S) B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz => avoidInsertSwap S B (Finset.mem_compl.mp hz) hx
  have ht := avoidInsertSum S B
  rw [← Finset.sum_add_sum_compl S, h₁, h₂, Finset.card_compl, Finset.card_compl,
    Nat.cast_sub S.card_le_univ] at ht
  rw [sub_mul _ _ (avoidPr S B)]
  exact eq_sub_of_add_eq' ht

-- Use signed subtraction in the recurrence. If k exceeds n then both
-- binomial coefficients vanish, so this form still holds.
private lemma chooseStep (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
  rcases le_or_gt k n with h | h
  · have he := congrArg (fun j : ℕ => (j : ℚ)) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_sub h] using he
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

private lemma avoidChoose (S B : Finset X) :
    avoidPr S B * ((Fintype.card X).choose S.card : ℚ) =
      ((Fintype.card X - B.card).choose S.card : ℚ) := by
  induction S using Finset.induction_on with
  | empty => simp [avoidPr, ind]
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx]
    apply mul_right_cancel₀ (show (S.card : ℚ) + 1 ≠ 0 by positivity)
    rw [mul_assoc, chooseStep, chooseStep]
    calc
      _ = (((Fintype.card X : ℚ) - S.card) * avoidPr (insert x S) B) *
            ((Fintype.card X).choose S.card : ℚ) := by ring
      _ = _ := by rw [avoidStep S B hx, ← ih]; ring

private lemma avoidPow [Nonempty X] (S B : Finset X) :
    avoidPr S B ≤ (1 - (B.card : ℚ) / Fintype.card X) ^ S.card := by
  have hn : (0 : ℚ) < Fintype.card X := by positivity
  have hb : (B.card : ℚ) ≤ Fintype.card X := by exact_mod_cast B.card_le_univ
  have hp := sub_nonneg.mpr ((div_le_one hn).mpr hb)
  induction S using Finset.induction_on with
  | empty => simp [avoidPr, ind]
  | @insert x S hx ih =>
    have hs : S.card < Fintype.card X := by
      apply Nat.lt_of_succ_le
      simpa [Finset.card_insert_of_notMem hx] using (insert x S).card_le_univ
    have hsq : (S.card : ℚ) < Fintype.card X := by exact_mod_cast hs
    have ha : 0 ≤ avoidPr S B := by
      refine Finset.expect_nonneg fun π _ => ?_
      unfold ind
      split <;> simp
    have hstep : ((Fintype.card X - B.card : ℕ) : ℚ) - S.card ≤
        ((Fintype.card X : ℚ) - S.card) * (1 - (B.card : ℚ) / Fintype.card X) := by
      rw [Nat.cast_sub B.card_le_univ, sub_mul, mul_sub, mul_one, mul_div_cancel₀ _ hn.ne',
        mul_sub, mul_one]
      linarith [show (0 : ℚ) ≤ (S.card : ℚ) * (B.card / (Fintype.card X : ℚ)) by positivity]
    rw [Finset.card_insert_of_notMem hx, pow_succ']
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hsq)).mp
    rw [avoidStep S B hx, ← mul_assoc]
    exact mul_le_mul hstep ih ha (mul_nonneg (sub_pos.mpr hsq).le hp)

/-- Exact hypergeometric avoidance probability and its with-replacement bound. -/
theorem noReplacement : NoReplacement := by
  intro X _ _ _ S B
  have hpos : 0 < ((Fintype.card X).choose S.card : ℚ) := by
    exact_mod_cast Nat.choose_pos S.card_le_univ
  exact ⟨(eq_div_iff hpos.ne').mpr (avoidChoose S B), avoidPow S B⟩

end
end GL
