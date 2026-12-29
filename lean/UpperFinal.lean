import UpperBuild
import Final

namespace «GL»

/-- For one family, restrict the uniform upper rule to the family and bound
the actual width of every correct rule from below. The lower bound is
independent of the upper witnesses and allows arbitrary finite label types. -/
theorem jointWidth (X : Type) [Fintype X] (d : ℕ)
    (hn : 2 ≤ Fintype.card X) (hd : 1 ≤ d) (C : Set (X → X → Prop))
    (hc : ∀ π : Equiv.Perm X, (fun a b => π a = b) ∈ C)
    (hdeg : ∀ R ∈ C, Degree R d) :
    (∃ q Q, SmallQ (Fintype.card X) d q ∧ LargeQ d q Q ∧
      (widthCap d q Q)^3 ≤ (64*d^2*(d+1)^2)^3 * (Fintype.card X)^2 ∧
      ∃ a b : ℕ, ∃ L : X → Fin a → Prop,
        ∃ M : (X → X → Prop) → Fin a → Fin b → Prop, ∃ U : X → Fin b → Prop,
          a ≤ (d+1)*q^2 ∧ b ≤ Q^2 ∧ max a b ≤ widthCap d q Q ∧ Correct C L M U) ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] (L : X → I → Prop)
      (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop),
      Correct C L M U →
        (Fintype.card X)^2 < (8 * max (Fintype.card I) (Fintype.card J))^3) := by
  constructor
  · obtain ⟨q, Q, hq, hQ, hcap, a, b, L, M, U, ha, hb, hr⟩ := upperWidth X d hn hd
    exact ⟨q, Q, hq, hQ, hcap, a, b, L, M, U, ha, hb, max_le_max ha hb,
      fun R hR => hr R (hdeg R hR)⟩
  · intro I J _ _ L M U hr
    exact lowerWidth C L M U hn hc hr

end «GL»

#check @«GL».lowerWidth
#print axioms «GL».lowerWidth
#check @«GL».jointWidth
#print axioms «GL».jointWidth
set_option pp.explicit true in
#check @«GL».jointWidth
