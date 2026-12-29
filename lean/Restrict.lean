import Defs

open scoped BigOperators
namespace GL
noncomputable section

variable {X I : Type}

/-- Embed the common (n−1)-point type by a ↦ ρ a. The omitted point is ρ x. -/
private def onRest (x : X) (ρ : Equiv.Perm X) (S : Finset X) :
    Finset {a : X // a ≠ x} :=
  S.preimage (fun a : {a : X // a ≠ x} => ρ a.val)
    (ρ.injective.comp Subtype.val_injective).injOn

private theorem mem_onRest (x : X) (ρ : Equiv.Perm X) (S : Finset X)
    (a : {a : X // a ≠ x}) : a ∈ onRest x ρ S ↔ ρ a.val ∈ S :=
  Finset.mem_preimage

private theorem card_onRest (x : X) (ρ : Equiv.Perm X) (S : Finset X)
    (h : ρ x ∉ S) : (onRest x ρ S).card = S.card := by
  classical
  have hr : ∀ z ∈ S, z ∈ Set.range (fun a : {a : X // a ≠ x} => ρ a.val) := by
    intro z hz
    have hzx : ρ.symm z ≠ x := by
      intro he
      apply h
      rw [← he, ρ.apply_symm_apply]
      exact hz
    exact ⟨⟨ρ.symm z, hzx⟩, ρ.apply_symm_apply z⟩
  rw [onRest, Finset.card_preimage, Finset.filter_true_of_mem hr]

private theorem family_onRest [Fintype I] (x : X) (ρ : Equiv.Perm X) (A : I → Finset X)
    (hA : ∀ i, (A i).Nonempty) (hx : ∀ i, ρ x ∉ A i) :
    (∀ i, (onRest x ρ (A i)).Nonempty) ∧ mass (fun i => onRest x ρ (A i)) = mass A := by
  have hc (i : I) := card_onRest x ρ (A i) (hx i)
  constructor
  · intro i
    rw [← Finset.card_pos, hc, Finset.card_pos]
    exact hA i
  · unfold mass
    simp_rw [hc]

private theorem rest_card [Fintype X] [DecidableEq X] (x : X) :
    Fintype.card {a : X // a ≠ x} = Fintype.card X - 1 := by
  simpa only [Fintype.card_subtype_eq] using
    Fintype.card_subtype_compl (fun a : X => a = x)

/-- Apply the hitting lemma on the two shores with x and y removed.
The lifted permutation reserves x ↦ y, and the selected edges avoid both points. -/
theorem hitDeleted (hit : HitBound) {X I J : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (x y : X)
    (A : I → Finset X) (B : J → Finset X) (hn : 2 ≤ Fintype.card X)
    (hA : ∀ i, (A i).Nonempty) (hB : ∀ j, (B j).Nonempty)
    (hx : ∀ i, x ∉ A i) (hy : ∀ j, y ∉ B j) (hs : Small A B) :
    ∃ (π : Equiv.Perm X) (D : Finset X), π x = y ∧ x ∉ D ∧
      (∀ i j, Hits π D (A i) (B j)) ∧ (∀ i, (A i \ D).Nonempty) ∧
      ∀ j, (B j \ D.image π).Nonempty := by
  -- Left inclusion omits x. Right inclusion followed by the swap omits y.
  let A' := fun i => onRest x (Equiv.refl X) (A i)
  let B' := fun j => onRest x (Equiv.swap x y) (B j)
  obtain ⟨hA', ha⟩ := family_onRest x (Equiv.refl X) A hA hx
  obtain ⟨hB', hb⟩ := family_onRest x (Equiv.swap x y) B hB (by
    rw [Equiv.swap_apply_left]
    exact hy)
  let : Nonempty {a : X // a ≠ x} := Fintype.card_pos_iff.mp (by
    rw [rest_card]
    exact Nat.sub_pos_of_lt hn)
  -- The stronger numeric hypothesis with n implies the required one with n−1.
  have hs' : Small A' B' := by
    have hu : 0 ≤ mass A := Finset.sum_nonneg fun _ _ => by positivity
    have hv : 0 ≤ mass B := Finset.sum_nonneg fun _ _ => by positivity
    have hm : 0 ≤ max (mass A) (mass B) := hu.trans (le_max_left _ _)
    unfold Small A' B'
    rw [ha, hb, rest_card]
    apply lt_of_le_of_lt _ hs
    gcongr
    exact Nat.sub_le _ _
  obtain ⟨τ, E, hits, leftFree, rightFree⟩ := hit A' B' hA' hB' hs'
  let π := (Equiv.Perm.ofSubtype τ).trans (Equiv.swap x y)
  have lift_eq (a : {a : X // a ≠ x}) : π a.val = Equiv.swap x y (τ a).val := by
    unfold π
    rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_coe]
  refine ⟨π, E.image Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · change Equiv.swap x y (Equiv.Perm.ofSubtype τ x) = y
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp), Equiv.swap_apply_left]
  · intro hxE
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp hxE
    exact a.property he
  · intro i j
    obtain ⟨a, haE, haA, haB⟩ := hits i j
    refine ⟨a.val, Finset.mem_image.mpr ⟨a, haE, rfl⟩, ?_, ?_⟩
    · exact (mem_onRest x (Equiv.refl X) (A i) a).mp haA
    · rw [lift_eq]
      exact (mem_onRest x (Equiv.swap x y) (B j) (τ a)).mp haB
  · intro i
    obtain ⟨a, hae⟩ := leftFree i
    obtain ⟨haA, haE⟩ := Finset.mem_sdiff.mp hae
    refine ⟨a.val, Finset.mem_sdiff.mpr ⟨(mem_onRest x (Equiv.refl X) (A i) a).mp haA, ?_⟩⟩
    intro h
    obtain ⟨b, hbE, hba⟩ := Finset.mem_image.mp h
    exact haE (Subtype.ext hba ▸ hbE)
  · intro j
    obtain ⟨b, hbe⟩ := rightFree j
    obtain ⟨hbB, hbE⟩ := Finset.mem_sdiff.mp hbe
    refine ⟨Equiv.swap x y b.val, Finset.mem_sdiff.mpr
      ⟨(mem_onRest x (Equiv.swap x y) (B j) b).mp hbB, ?_⟩⟩
    intro h
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h
    obtain ⟨c, hcE, rfl⟩ := Finset.mem_image.mp ha
    rw [lift_eq] at hab
    have hcb : τ c = b := Subtype.ext ((Equiv.swap x y).injective hab)
    exact hbE (Finset.mem_image.mpr ⟨c, hcE, hcb⟩)

end
end GL
