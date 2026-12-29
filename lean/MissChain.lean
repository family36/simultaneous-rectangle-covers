import ExactDefs
import Mathlib.Analysis.Complex.Exponential

open scoped BigOperators
namespace GL
noncomputable section

/- Fix the coins and average over permutations. The rectangle is missed
   precisely when every retained point of A has image outside B. -/
private theorem average_avoid {X : Type} [Fintype X] [DecidableEq X] (A B : Finset X) :
    (𝔼 ω : Sample X, ind (¬ Hits ω.1 (dom ω) A B)) =
      𝔼 c : X → Fin 4, avoidPr (A.filter (fun x => c x = 0)) B := by
  have swap (g : Sample X → ℚ) :
      (𝔼 ω, g ω) = 𝔼 c : X → Fin 4, 𝔼 π : Equiv.Perm X, g (π, c) :=
    (Finset.expect_product Finset.univ Finset.univ g).trans (Finset.expect_comm _ _ _)
  rw [swap]
  refine Finset.expect_congr rfl fun c _ => ?_
  unfold avoidPr
  refine Finset.expect_congr rfl fun π _ => ?_
  apply congrArg ind
  apply propext
  constructor
  · intro h x hx hB
    obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
    exact h ⟨x, by simpa [dom] using hxc, hxA, hB⟩
  · rintro h ⟨x, hxD, hxA, hxB⟩
    exact h x (Finset.mem_filter.mpr ⟨hxA, by simpa [dom] using hxD⟩) hxB

/- The rational endpoints of the estimate in §3 are compared in ℝ
   via exp (−ab/(4N)). -/
private theorem miss_exp_bound (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hbN : b ≤ N) :
    (1 - (b : ℚ) / (4 * N)) ^ a ≤ 4 * (N : ℚ) / (a * (b : ℚ)) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hbN' : (b : ℝ) ≤ N := by exact_mod_cast hbN
  have hN := hb'.trans_le hbN'
  let p : ℝ := (b : ℝ) / (4 * N)
  have hp : 0 < p := by
    unfold p
    positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  calc
    (1 - p) ^ a ≤ Real.exp (-p) ^ a :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp1) (Real.one_sub_le_exp_neg p) a
    _ = Real.exp (-((a : ℝ) * p)) := by rw [← Real.exp_nat_mul, mul_neg]
    _ ≤ ((a : ℝ) * p)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (mul_pos ha' hp) (by linarith [Real.add_one_le_exp ((a : ℝ) * p)])
    _ = 4 * (N : ℝ) / (a * (b : ℝ)) := by
      unfold p
      rw [← mul_div_assoc, inv_div]

theorem missChain (nr : NoReplacement) (avg : CoinAverage) : MissChain := by
  intro X _ _ _ A B hA hB
  refine ⟨?_, miss_exp_bound _ _ _ (Finset.card_pos.mpr hA) (Finset.card_pos.mpr hB)
    (Finset.card_le_univ B)⟩
  rw [average_avoid]
  calc
    _ ≤ 𝔼 c : X → Fin 4, (1 - (B.card : ℚ) / Fintype.card X) ^
        (A.filter (fun x => c x = 0)).card :=
      Finset.expect_le_expect fun c _ => (nr (A.filter (fun x => c x = 0)) B).2
    _ = _ := by
      rw [avg]
      apply congrArg (fun r : ℚ => r ^ A.card)
      simp only [div_eq_mul_inv, mul_inv]
      ring

theorem viaChain (ht : TailBounds) (hm : MissChain) : TailBounds := by
  intro X _ _ _
  obtain ⟨hl, hr, _⟩ := ht (X := X)
  refine ⟨hl, hr, ?_⟩
  intro A B hA hB
  obtain ⟨hpow, hexp⟩ := hm A B hA hB
  exact hpow.trans hexp

end
end GL
