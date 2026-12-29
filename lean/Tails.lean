import Defs

open scoped BigOperators
namespace GL
noncomputable section

private theorem ind_inter_card {X : Type} [DecidableEq X] (A D : Finset X) :
    (∑ x ∈ A, ind (x ∈ D)) = ((A ∩ D).card : ℚ) := by
  have hfilter : A.filter (fun x => x ∈ D) = A ∩ D := by
    ext x
    simp
  calc
    _ = ∑ x ∈ A, if x ∈ D then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : x ∈ D <;> simp [ind, hx]
    _ = _ := by
      rw [← Finset.sum_filter, hfilter]
      simp

/- On either side, using half the set entails an upward deviation of at least a/4. -/
private theorem half_tail {X Ω : Type} [DecidableEq X] [Fintype Ω] [Nonempty Ω]
    (dev : Deviation) (D : Ω → Finset X)
    (law : Marginals (fun x ω => x ∈ D ω) (1 / 4)) (A : Finset X) (hA : A.Nonempty) :
    (𝔼 ω, ind (A.card ≤ 2 * (A ∩ D ω).card)) ≤ 3 / (A.card : ℚ) := by
  have ha : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hd : (0 : ℚ) < (A.card : ℚ) / 4 := by positivity
  refine (dev A (fun x ω => x ∈ D ω) (1 / 4) ((A.card : ℚ) / 4)
    (fun ω => A.card ≤ 2 * (A ∩ D ω).card) law hd ?_).trans ?_
  · intro ω h
    rw [ind_inter_card]
    have hh : (A.card : ℚ) ≤ 2 * ((A ∩ D ω).card : ℚ) := by exact_mod_cast h
    exact pow_le_pow_left₀ hd.le (by linarith) 2
  · apply le_of_eq
    field_simp
    ring

theorem tails (law : SampleLaw) (dev : Deviation) : TailBounds := by
  intro X _ _ _
  obtain ⟨hl, hr, hm⟩ := law (X := X)
  refine ⟨half_tail dev dom hl, half_tail dev (fun ω => (dom ω).image ω.1) hr, ?_⟩
  intro A B hA hB
  have hN : 0 < (Fintype.card X : ℚ) := by exact_mod_cast Fintype.card_pos
  have ha : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hb : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  let p : ℚ := (B.card : ℚ) / (4 * (Fintype.card X : ℚ))
  have hp : 0 < p := by
    unfold p
    positivity
  have hδ := mul_pos ha hp
  -- A missed rectangle has zero retained edges, so the deviation equals the mean.
  refine (dev A (fun (x : X) (ω : Sample X) => x ∈ dom ω ∧ ω.1 x ∈ B)
    p ((A.card : ℚ) * p) (fun ω => ¬ Hits ω.1 (dom ω) A B) (hm B) hδ ?_).trans ?_
  · intro ω h
    have hz : (∑ x ∈ A, ind (x ∈ dom ω ∧ ω.1 x ∈ B)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hnot : ¬ (x ∈ dom ω ∧ ω.1 x ∈ B) :=
        fun hx' => h ⟨x, hx'.1, hx, hx'.2⟩
      simp [ind, hnot]
    rw [hz, zero_sub, neg_sq]
  · calc
      _ ≤ ((A.card : ℚ) * p) / ((A.card : ℚ) * p) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_of_le_one_right hδ.le (sub_le_self _ hp.le)
      _ = 4 * (Fintype.card X : ℚ) / ((A.card : ℚ) * (B.card : ℚ)) := by
        unfold p
        field_simp

end
end GL
