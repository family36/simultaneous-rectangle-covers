import UpperDefs
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

namespace GL

/-- Minimize the exponent and retain the failed test at the preceding power. -/
private theorem leastTwoPow (P : ℕ → Prop) (h₁ : ¬ P 1) (hex : ∃ i : ℕ, P (2^i)) :
    ∃ q, TwoPow q ∧ P q ∧ (∀ m, TwoPow m → P m → q ≤ m) ∧
      ∃ r : ℕ, q = 2*r ∧ ¬ P r := by
  classical
  have hs : P (2 ^ Nat.find hex) := Nat.find_spec hex
  refine ⟨2 ^ Nat.find hex, ⟨_, rfl⟩, hs, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ hi
    exact Nat.pow_le_pow_right (by decide) (Nat.find_min' hex hi)
  · have hnz : Nat.find hex ≠ 0 := by
      intro h
      rw [h, Nat.pow_zero] at hs
      exact h₁ hs
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    refine ⟨2^i, ?_, Nat.find_min hex (m := i) (by rw [hi]; exact Nat.lt_succ_self _)⟩
    rw [hi, Nat.pow_succ, Nat.mul_comm]

/-- The failed test gives either a bound for the cube or a bound for the base. -/
private theorem roundSmall (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ q, SmallQ n d q ∧ q^3 ≤ (2*(d+1))^3 * n := by
  have hex : ∃ i : ℕ, n ≤ (2^i)^3 ∧ d+1 ≤ 2^i := by
    have h : n+d < 2^(n+d) := Nat.lt_pow_self (by decide)
    refine ⟨n+d, le_trans ?_ (Nat.le_self_pow (by decide) _), by omega⟩
    omega
  obtain ⟨q, hp, ⟨hc, hdq⟩, hmin, r, he, hr⟩ :=
    leastTwoPow (fun m => n ≤ m^3 ∧ d+1 ≤ m) (fun h => by omega) hex
  refine ⟨q, ⟨hp, hc, hdq, fun m hm h₁ h₂ => hmin m hm ⟨h₁, h₂⟩⟩, ?_⟩
  rw [he, Nat.mul_pow, Nat.mul_pow]
  by_cases h : n ≤ r^3
  · have hr' : r ≤ d+1 := (lt_of_not_ge (fun h' => hr ⟨h, h'⟩)).le
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr' 3))
      (Nat.le_mul_of_pos_right _ (by omega))
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (lt_of_not_ge h).le
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))

private theorem roundLarge (d q : ℕ) (hd : 1 ≤ d) (hq : d+1 ≤ q) :
    ∃ Q, LargeQ d q Q ∧ Q ≤ 4*d*q := by
  have hq' : q ≤ 2*d*q := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨Q, hp, hQ, hmin, r, he, hr⟩ :=
    leastTwoPow (fun m => 2*d*q < m) (by omega) ⟨2*d*q, Nat.lt_pow_self (by decide)⟩
  refine ⟨Q, ⟨hp, hQ, hmin⟩, ?_⟩
  calc
    Q = 2*r := he
    _ ≤ 2*(2*d*q) := Nat.mul_le_mul_left _ (le_of_not_gt hr)
    _ = 4*d*q := by ring

/-- Both widths are at most (4*d*q)². Cubing avoids any real powers. -/
theorem roundSizes (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ∃ q Q, SmallQ n d q ∧ LargeQ d q Q ∧
      (widthCap d q Q)^3 ≤ (64*d^2*(d+1)^2)^3 * n^2 := by
  obtain ⟨q, hq, hc⟩ := roundSmall n d hn hd
  obtain ⟨Q, hQ, hb⟩ := roundLarge d q hd hq.2.2.1
  have hl : d+1 ≤ (4*d)^2 :=
    le_trans (show d+1 ≤ 4*d by omega) (Nat.le_self_pow (by decide) _)
  have hw : widthCap d q Q ≤ (4*d*q)^2 := by
    refine max_le ?_ (Nat.pow_le_pow_left hb 2)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ hl
  refine ⟨q, Q, hq, hQ, ?_⟩
  calc
    (widthCap d q Q)^3 ≤ ((4*d*q)^2)^3 := Nat.pow_le_pow_left hw 3
    _ = (4*d)^6 * (q^3)^2 := by ring
    _ ≤ (4*d)^6 * ((2*(d+1))^3 * n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
    _ = (64*d^2*(d+1)^2)^3 * n^2 := by ring

theorem exampleSizes : SmallQ (64^3) 1 64 ∧ LargeQ 1 64 256 := by
  refine ⟨⟨⟨6, rfl⟩, le_rfl, by decide, ?_⟩, ⟨⟨8, rfl⟩, by decide, ?_⟩⟩
  · intro m _ hm _
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge hm)
  · rintro _ ⟨i, rfl⟩ hi
    have he : 8 ≤ i := by
      by_contra h
      have hle : 2^i ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
      exact hi.not_ge hle
    exact Nat.pow_le_pow_right (by decide : 0 < 2) he

end GL
