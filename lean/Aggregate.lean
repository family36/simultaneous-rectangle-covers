import Defs

/-! Section 3. Find a partial matching with more free vertices in every
set than there are unhit index pairs, counting even repeated sets separately. -/

open scoped BigOperators
namespace GL
noncomputable section

variable {X I J : Type} [Fintype I] [Fintype J] [DecidableEq X]

/-- Number of sets on a given shore whose used vertices reach half the set. -/
private def crowded (A : I → Finset X) (D : Finset X) : ℚ :=
  ∑ i, ind ((A i).card ≤ 2 * (A i ∩ D).card)

private theorem indNonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

private theorem crowdedNonneg (A : I → Finset X) (D : Finset X) :
    0 ≤ crowded A D :=
  Finset.sum_nonneg fun _ _ => indNonneg _

private theorem expectCrowded {Ω : Type} [Fintype Ω]
    (A : I → Finset X) (used : Ω → Finset X)
    (hA : ∀ i, (A i).Nonempty)
    (tail : ∀ S : Finset X, S.Nonempty →
      (𝔼 ω, ind (S.card ≤ 2 * (S ∩ used ω).card)) ≤ 3 / (S.card : ℚ)) :
    (𝔼 ω, crowded A (used ω)) ≤ 3 * mass A := by
  unfold crowded mass
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc, mul_one]
  exact tail (A i) (hA i)

private theorem expectMissing [Fintype X] (A : I → Finset X) (B : J → Finset X)
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ j, (B j).Nonempty)
    (tail : ∀ S T : Finset X, S.Nonempty → T.Nonempty →
      (𝔼 ω : Sample X, ind (¬ Hits ω.1 (dom ω) S T)) ≤
        4 * (Fintype.card X : ℚ) / (S.card * (T.card : ℚ))) :
    (𝔼 ω : Sample X, ((missing ω.1 (dom ω) A B).card : ℚ)) ≤
      4 * (Fintype.card X : ℚ) * (mass A * mass B) := by
  classical
  have card_eq (ω : Sample X) :
      ((missing ω.1 (dom ω) A B).card : ℚ) =
      ∑ p : I × J, ind (¬ Hits ω.1 (dom ω) (A p.1) (B p.2)) := by
    unfold missing
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : Hits ω.1 (dom ω) (A p.1) (B p.2) <;> simp [ind, h]
  simp_rw [card_eq]
  unfold mass
  rw [Finset.expect_sum_comm, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  exact tail (A i) (B j) (hA i) (hB j)

/-- Recover the strict surplus on either shore from the two strict bounds. -/
private theorem freeSurplus (A : I → Finset X) (D : Finset X)
    (hA : ∀ i, (A i).Nonempty) {h : ℚ} {m : ℕ}
    (hmass : mass A ≤ h) (hc : crowded A D < 1) (hm : 2 * h * m < 1) :
    ∀ i, m < (A i \ D).card := by
  intro i
  have hi : ind ((A i).card ≤ 2 * (A i ∩ D).card) ≤ crowded A D := by
    unfold crowded
    exact Finset.single_le_sum (fun _ _ => indNonneg _) (Finset.mem_univ i)
  have hused : 2 * (A i ∩ D).card < (A i).card := by
    apply lt_of_not_ge
    intro hbad
    have := hi.trans_lt hc
    simp [ind, hbad] at this
  have hinv : (1 : ℚ) / (A i).card ≤ mass A := by
    unfold mass
    exact Finset.single_le_sum (f := fun j => (1 : ℚ) / (A j).card)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hpos : 0 < ((A i).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (hA i)
  have hratio : 2 * (m : ℚ) / (A i).card < 1 := calc
    _ = 2 * (m : ℚ) * (1 / (A i).card) := by rw [← mul_div_assoc, mul_one]
    _ ≤ 2 * (m : ℚ) * h := mul_le_mul_of_nonneg_left (hinv.trans hmass) (by positivity)
    _ = 2 * h * m := by ring
    _ < 1 := hm
  have hcount : 2 * m < (A i).card := by
    have ht := (div_lt_iff₀ hpos).mp hratio
    rw [one_mul] at ht
    exact_mod_cast ht
  have := Finset.card_sdiff_add_card_inter (A i) D
  omega

/-- Combine both counts of bad sets and the number of missed pairs weighted
by twice the larger reciprocal sum. Their total has expectation below one. -/
theorem seed : TailBounds → SeedBound := by
  intro tails X I J _ _ _ _ _ _ _ A B hA hB hsmall
  obtain ⟨tA, tB, tM⟩ := tails (X := X)
  let h := max (mass A) (mass B)
  have hh : 0 ≤ h := by
    apply le_trans _ (le_max_left _ _)
    unfold mass
    exact Finset.sum_nonneg fun _ _ => by positivity
  have eA := expectCrowded A dom hA tA
  have eB := expectCrowded B (fun ω : Sample X => (dom ω).image ω.1) hB tB
  have eM := expectMissing A B hA hB tM
  have he : (𝔼 ω : Sample X,
      (crowded A (dom ω) + crowded B ((dom ω).image ω.1) +
        2 * h * (missing ω.1 (dom ω) A B).card)) < 1 := by
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]
    refine lt_of_le_of_lt (add_le_add (add_le_add eA eB)
      (mul_le_mul_of_nonneg_left eM (show 0 ≤ 2 * h by positivity))) ?_
    unfold Small at hsmall
    unfold h
    convert hsmall using 1
    ring
  obtain ⟨ω, _, hw⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty he
  have h0 := crowdedNonneg A (dom ω)
  have h1 := crowdedNonneg B ((dom ω).image ω.1)
  have h2 : 0 ≤ 2 * h * (missing ω.1 (dom ω) A B).card := by positivity
  have hm := lt_of_le_of_lt (le_add_of_nonneg_left (add_nonneg h0 h1)) hw
  have hc := lt_of_le_of_lt (le_add_of_nonneg_right h2) hw
  exact ⟨ω.1, dom ω,
    freeSurplus A (dom ω) hA (le_max_left _ _) ((le_add_of_nonneg_right h1).trans_lt hc) hm,
    freeSurplus B ((dom ω).image ω.1) hB (le_max_right _ _)
      ((le_add_of_nonneg_left h0).trans_lt hc) hm⟩

end
end GL
