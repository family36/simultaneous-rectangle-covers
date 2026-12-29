import UpperDefs
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GL

/-- Each member of s rules out at most k positions by colliding with x. -/
private theorem existsAvoid {X I V : Type} [Fintype I] {k : ℕ}
    (f : I → X → V)
    (hc : ∀ a b, a ≠ b → (pts fun i => f i a = f i b).card ≤ k)
    (s : Finset X) (x : X) (hx : x ∉ s) (hsize : s.card * k < Fintype.card I) :
    ∃ i, ∀ a ∈ s, f i a ≠ f i x := by
  classical
  let bad := fun a => pts fun i => f i a = f i x
  have hbad : (s.biUnion bad).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul s bad k ?_) hsize
    exact fun a ha => hc a x (fun e => hx (e ▸ ha))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  exact ⟨i, fun a ha he => hi (Finset.mem_biUnion.mpr ⟨a, ha, mem_pts.mpr he⟩)⟩

/-- Number both families of marks once, preserving the same three tests. -/
private theorem fitsOfCorrect {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {C : Set (X → X → Prop)} {l r : ℕ} (L : X → I → Prop)
    (M : (X → X → Prop) → I → J → Prop) (U : X → J → Prop)
    (hl : Fintype.card I ≤ l) (hr : Fintype.card J ≤ r) (hc : Correct C L M U) :
    Fits X C l r := by
  let p := (Fintype.equivFin I).symm
  let q := (Fintype.equivFin J).symm
  refine ⟨Fintype.card I, Fintype.card J, fun x i => L x (p i),
    fun R i j => M R (p i) (q j), fun y j => U y (q j), hl, hr, ?_⟩
  intro R hR x y
  constructor
  · intro hxy
    obtain ⟨i, j, hij⟩ := (hc R hR x y).mp hxy
    obtain ⟨a, rfl⟩ := p.surjective i
    obtain ⟨b, rfl⟩ := q.surjective j
    exact ⟨a, b, hij⟩
  · rintro ⟨a, b, hab⟩
    exact (hc R hR x y).mpr ⟨p a, q b, hab⟩

/-- Fixed endpoint tests with a middle test for rectangles disjoint from R. -/
theorem coverRule {X F G : Type} [Fintype X] [Fintype F] [Fintype G]
    (d : ℕ) (f : Fin (d+1) → X → F × F) (g : G → X → G)
    (hs : ∀ i v, (pts fun x => f i x = v).card ≤ Fintype.card F)
    (hl : ∀ x y, x ≠ y → (pts fun i => f i x = f i y).card ≤ 1)
    (hr : ∀ x y, x ≠ y → (pts fun z => g z x = g z y).card ≤ 2)
    (hQ : 2*d*Fintype.card F < Fintype.card G) :
    Fits X {R | Degree R d} ((d+1)*(Fintype.card F)^2) ((Fintype.card G)^2) := by
  classical
  let L : X → Fin (d+1) × F × F → Prop := fun x i => f i.1 x = i.2
  let U : X → G × G → Prop := fun y j => g j.1 y = j.2
  let M := fun (R : X → X → Prop) i j => ∀ a b, L a i → U b j → ¬ R a b
  refine fitsOfCorrect L M U ?_ ?_ ?_
  · simp [pow_two]
  · simp [pow_two]
  intro R hR x y
  change Degree R d at hR
  constructor
  · intro hxy
    -- Avoid all forbidden sources at y, using the incoming degree.
    let S := pts fun a => R a y
    have hx : x ∉ S := fun hx => hxy ((mem_pts (P := fun a => R a y)).mp hx)
    have hS : S.card * 1 < Fintype.card (Fin (d+1)) := by
      rw [Nat.mul_one, Fintype.card_fin]
      exact Nat.lt_succ_of_le (hR.2 y)
    obtain ⟨i, hi⟩ := existsAvoid f hl S x hx hS
    -- B is the union of forbidden destinations from the chosen left group A.
    let A := pts fun a => f i a = f i x
    let B := A.biUnion fun a => pts (R a)
    have hy : y ∉ B := by
      intro hy
      obtain ⟨a, ha, hay⟩ := Finset.mem_biUnion.mp hy
      have haS : a ∈ S := mem_pts.mpr (mem_pts.mp hay)
      exact hi a haS ((mem_pts (P := fun u => f i u = f i x)).mp ha)
    have hB : B.card ≤ d * Fintype.card F := by
      calc
        B.card ≤ A.card * d :=
          Finset.card_biUnion_le_card_mul A (fun a => pts (R a)) d (fun a _ => hR.1 a)
        _ ≤ Fintype.card F * d := Nat.mul_le_mul_right d (hs i (f i x))
        _ = d * Fintype.card F := Nat.mul_comm _ _
    -- Avoid every member of B at one evaluation position.
    have hz : B.card * 2 < Fintype.card G := by
      rw [Nat.mul_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hB) (by rw [← Nat.mul_assoc]; exact hQ)
    obtain ⟨z, hsep⟩ := existsAvoid g hr B y hy hz
    refine ⟨(i, f i x), (z, g z y), rfl, ?_, rfl⟩
    intro a b ha hb hab
    exact hsep b (Finset.mem_biUnion.mpr ⟨a, mem_pts.mpr ha, mem_pts.mpr hab⟩) hb
  · rintro ⟨i, j, hx, hm, hy⟩
    exact hm x y hx hy

end GL
