import UpperFields
import UpperLeft
import UpperRight
import UpperCover
import UpperRound

namespace «GL»

/-- The construction needs the size bounds, but does not use minimality. -/
theorem upperForSizes (X : Type) [Fintype X] (d q Q : ℕ)
    (hd : 1 ≤ d) (hp : TwoPow q) (hn : Fintype.card X ≤ q^3)
    (hdq : d+1 ≤ q) (hpQ : TwoPow Q) (hQ : 2*d*q < Q) :
    Fits X {R | Degree R d} ((d+1)*q^2) (Q^2) := by
  have hqQ : q ≤ Q := by
    calc
      q = 1*q := (one_mul q).symm
      _ ≤ 2*d*q := Nat.mul_le_mul_right q (by omega)
      _ ≤ Q := hQ.le
  obtain ⟨F, fldF, finF, hF⟩ := finiteField q hp (by omega)
  obtain ⟨G, fldG, finG, hG⟩ := finiteField Q hpQ (by omega)
  obtain ⟨eF⟩ := cubeEmbed X F (by rw [hF]; exact hn)
  obtain ⟨eG⟩ := cubeEmbed X G (by
    rw [hG]
    exact hn.trans (Nat.pow_le_pow_left hqQ 3))
  obtain ⟨t⟩ : Nonempty (Fin (d+1) ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hF]; exact hdq)
  obtain ⟨f, hs, hl⟩ := leftCode d eF t
  obtain ⟨g, hr⟩ := rightCode eG
  have hsep : 2*d*Fintype.card F < Fintype.card G := by
    rw [hF, hG]
    exact hQ
  simpa only [hF, hG] using coverRule d f g hs hl hr hsep

/-- One rule for every relation satisfying both degree bounds. -/
theorem upperWidth (X : Type) [Fintype X] (d : ℕ)
    (hn : 2 ≤ Fintype.card X) (hd : 1 ≤ d) :
    ∃ q Q, SmallQ (Fintype.card X) d q ∧ LargeQ d q Q ∧
      (widthCap d q Q)^3 ≤ (64*d^2*(d+1)^2)^3 * (Fintype.card X)^2 ∧
      Fits X {R | Degree R d} ((d+1)*q^2) (Q^2) := by
  obtain ⟨q, Q, hq, hQ, hcap⟩ := roundSizes (Fintype.card X) d hn hd
  exact ⟨q, Q, hq, hQ, hcap,
    upperForSizes X d q Q hd hq.1 hq.2.1 hq.2.2.1 hQ.1 hQ.2.1⟩

/-- The two individual bounds and their sum with the two terminals hold
for the same rule, for any numbering type of the specified size. -/
theorem upperExample (X : Type) [Fintype X] (hn : Fintype.card X = 64^3) :
    ∃ a b : ℕ, ∃ L : X → Fin a → Prop,
      ∃ M : (X → X → Prop) → Fin a → Fin b → Prop, ∃ U : X → Fin b → Prop,
        a ≤ 8192 ∧ b ≤ 65536 ∧ a+b+2 ≤ 73730 ∧ Correct {R | Degree R 1} L M U := by
  obtain ⟨hq, hQ⟩ := exampleSizes
  have hsize : Fintype.card X ≤ 64^3 := hn.le
  obtain ⟨a, b, L, M, U, ha, hb, hr⟩ :=
    upperForSizes X 1 64 256 (by decide) hq.1 hsize hq.2.2.1 hQ.1 hQ.2.1
  change a ≤ 8192 at ha
  change b ≤ 65536 at hb
  exact ⟨a, b, L, M, U, ha, hb, by omega, hr⟩

end «GL»

#print «GL».pts
#print «GL».Degree
#print «GL».Correct
#print «GL».Fits
set_option pp.explicit true in
#print «GL».Fits
#print «GL».TwoPow
#print «GL».SmallQ
#print «GL».LargeQ
#print «GL».widthCap

#check @«GL».mem_pts
#print axioms «GL».mem_pts
#check @«GL».finiteField
#print axioms «GL».finiteField
#check @«GL».cubeEmbed
#print axioms «GL».cubeEmbed
#check @«GL».leftCode
#print axioms «GL».leftCode
#check @«GL».rightCode
#print axioms «GL».rightCode
#check @«GL».coverRule
#print axioms «GL».coverRule
#check @«GL».roundSizes
#print axioms «GL».roundSizes
#check @«GL».exampleSizes
#print axioms «GL».exampleSizes
#check @«GL».upperForSizes
#print axioms «GL».upperForSizes
#check @«GL».upperWidth
#print axioms «GL».upperWidth
#check @«GL».upperExample
#print axioms «GL».upperExample

set_option pp.explicit true in
#check @«GL».upperForSizes
set_option pp.explicit true in
#check @«GL».upperWidth
set_option pp.explicit true in
#check @«GL».upperExample
