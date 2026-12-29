import PermLaw
import SampleLaw
import Variance
import Tails
import NoReplace
import CoinAverage
import MissChain
import Aggregate
import Repair
import Weights
import Model

open scoped BigOperators
namespace GL
noncomputable section

/-- Use the two deviation bounds for used endpoints and the sampling
without replacement calculation of §3 for missed rectangles. -/
theorem verifiedTails : TailBounds :=
  viaChain (tails (sampleLaw permLaw) deviation) (missChain noReplacement coinAverage)

theorem partialExists : SeedBound := seed verifiedTails

theorem hitAll : HitBound := repair partialExists

theorem obstruction : Obstruct := obstruct hitAll

/-- Lower bound for every upper bound k on the width.
The two shores share a numbering type. No degree bound is needed. -/
theorem lowerBound {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (C : Set (X → X → Prop)) (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop)
    (hn : 2 ≤ Fintype.card X)
    (hc : ∀ π : Equiv.Perm X, (fun a b => π a = b) ∈ C)
    (hr : ∀ R ∈ C, ∀ x y, ¬ R x y ↔ ∃ i j, L x i ∧ M R i j ∧ U y j)
    (k : ℕ) (hk : max (Fintype.card I) (Fintype.card J) ≤ k) :
    (Fintype.card X)^2 < (8*k)^3 :=
  model obstruction C L M U hn hc hr k hk

/-- Strict lower bound for the actual width of every correct rule. -/
theorem lowerWidth {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    (C : Set (X → X → Prop)) (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop)
    (hn : 2 ≤ Fintype.card X)
    (hc : ∀ π : Equiv.Perm X, (fun a b => π a = b) ∈ C)
    (hr : ∀ R ∈ C, ∀ x y, ¬ R x y ↔ ∃ i j, L x i ∧ M R i j ∧ U y j) :
    (Fintype.card X)^2 < (8 * max (Fintype.card I) (Fintype.card J))^3 :=
  modelWidth obstruction C L M U hn hc hr

end
end GL

#check GL.verifiedTails
#print axioms GL.verifiedTails
#check GL.partialExists
#print axioms GL.partialExists
#check GL.hitAll
#print axioms GL.hitAll
#check GL.obstruction
#print axioms GL.obstruction
#check GL.lowerBound
#print axioms GL.lowerBound
#check GL.lowerWidth
#print axioms GL.lowerWidth
