import Defs

/-! Deterministic completion of the partial matching in §3. -/

open scoped BigOperators
namespace GL
noncomputable section

variable {X I J : Type} [Fintype I] [Fintype J]

private theorem mem_missing_iff (π : Equiv.Perm X) (D : Finset X)
    (A : I → Finset X) (B : J → Finset X) (p : I × J) :
    p ∈ missing π D A B ↔ ¬ Hits π D (A p.1) (B p.2) := by
  classical
  simp [missing]

variable [DecidableEq X]

-- Each added edge consumes at most one point of any set on a given side.
private theorem room_after_insert {m n : ℕ} {S D : Finset X} (x : X)
    (hm : m < n) (hs : n < (S \ D).card) :
    m < (S \ insert x D).card := by
  rw [Finset.sdiff_insert, Finset.card_erase_eq_ite]
  split <;> omega

/-- Extend a partial matching whenever every set has more unused vertices
than there are missed index pairs. All selected edges survive, and at most
one new edge per initially missed pair is needed. -/
theorem repair_of_missing (A : I → Finset X) (B : J → Finset X)
    (π : Equiv.Perm X) (D : Finset X)
    (hA : ∀ i, (missing π D A B).card < (A i \ D).card)
    (hB : ∀ j, (missing π D A B).card < (B j \ D.image π).card) :
    ∃ (τ : Equiv.Perm X) (T : Finset X),
      D ⊆ T ∧ (∀ x ∈ D, τ x = π x) ∧ T.card ≤ D.card + (missing π D A B).card ∧
      (∀ i j, Hits τ T (A i) (B j)) ∧
      (∀ i, (A i \ T).Nonempty) ∧ ∀ j, (B j \ T.image τ).Nonempty := by
  classical
  by_cases h : (missing π D A B).Nonempty
  · obtain ⟨⟨i, j⟩, hij⟩ := h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hA i))
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hB j))
    obtain ⟨haA, haD⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbB, hbD⟩ := Finset.mem_sdiff.mp hb
    -- Both swapped values are outside the old image, even if they coincide.
    let σ : Equiv.Perm X := π.trans (Equiv.swap (π a) b)
    have hσa : σ a = b := Equiv.swap_apply_left _ _
    have hσ : ∀ x ∈ D, σ x = π x := by
      intro x hx
      apply Equiv.swap_apply_of_ne_of_ne
      · intro heq
        exact haD (π.injective heq ▸ hx)
      · intro heq
        exact hbD (Finset.mem_image.mpr ⟨x, hx, heq⟩)
    have himage : (insert a D).image σ = insert b (D.image π) := by
      have heq : D.image σ = D.image π := Finset.image_congr fun x hx => hσ x hx
      rw [Finset.image_insert, hσa, heq]
    have hdrop : (missing σ (insert a D) A B).card < (missing π D A B).card := by
      apply Finset.card_lt_card
      constructor
      · intro p hp
        apply (mem_missing_iff _ _ _ _ _).mpr
        rintro ⟨x, hx, hxA, hxB⟩
        apply (mem_missing_iff _ _ _ _ _).mp hp
        exact ⟨x, Finset.mem_insert_of_mem hx, hxA, by rw [hσ x hx]; exact hxB⟩
      · intro hsub
        apply (mem_missing_iff _ _ _ _ _).mp (hsub hij)
        exact ⟨a, Finset.mem_insert_self _ _, haA, by rw [hσa]; exact hbB⟩
    obtain ⟨τ, T, hT, hτ, hcard, hrest⟩ := repair_of_missing A B σ (insert a D)
      (fun k => room_after_insert a hdrop (hA k))
      (fun l => by rw [himage]; exact room_after_insert b hdrop (hB l))
    refine ⟨τ, T, fun _ hx => hT (Finset.mem_insert_of_mem hx), ?_, ?_, hrest⟩
    · exact fun x hx => (hτ x (Finset.mem_insert_of_mem hx)).trans (hσ x hx)
    · rw [Finset.card_insert_of_notMem haD] at hcard
      omega
  · refine ⟨π, D, fun _ hx => hx, fun _ _ => rfl, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · intro i j
      by_contra hn
      exact h ⟨(i, j), (mem_missing_iff _ _ _ _ _).mpr hn⟩
    · exact fun i => Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hA i))
    · exact fun j => Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hB j))
termination_by (missing π D A B).card
decreasing_by exact hdrop

theorem repair : SeedBound → HitBound := by
  intro hs X I J _ _ _ _ _ _ _ A B hA hB hsmall
  obtain ⟨π, D, ha, hb⟩ := hs A B hA hB hsmall
  obtain ⟨τ, T, _, _, _, h⟩ := repair_of_missing A B π D ha hb
  exact ⟨τ, T, h⟩

end
end GL
