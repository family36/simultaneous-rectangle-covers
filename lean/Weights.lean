import Restrict

open scoped BigOperators
namespace GL
noncomputable section

variable {X I : Type} [DecidableEq X]

/-- Weight at x, using only the indices incident to x. -/
private def weight [Fintype I] (A : I → Finset X) (x : X) : ℚ :=
  ∑ i : {i // x ∈ A i}, (1 : ℚ) / (A i.val).card

private def deleted (A : I → Finset X) (x : X) : {i // x ∈ A i} → Finset X :=
  fun i => (A i.val).erase x

/-- A nonempty set contributes one in total. An empty set contributes zero. -/
private theorem contribution [Fintype X] (S : Finset X) :
    (∑ x, if x ∈ S then (1 : ℚ) / S.card else 0) ≤ 1 := by
  rw [Fintype.sum_ite_mem S (fun _ => (1 : ℚ) / S.card), Finset.sum_const, nsmul_eq_mul]
  by_cases hs : S.card = 0
  · simp [hs]
  · have hp : (S.card : ℚ) ≠ 0 := by exact_mod_cast hs
    apply le_of_eq
    field_simp

private theorem low_weight [Fintype X] [Nonempty X] [Fintype I]
    (A : I → Finset X) {k : ℕ} (hk : Fintype.card I ≤ k) :
    ∃ x, weight A x ≤ (k : ℚ) / Fintype.card X := by
  have heq (x : X) :
      weight A x = ∑ i, if x ∈ A i then (1 : ℚ) / (A i).card else 0 := by
    let s := Finset.univ.filter fun i => x ∈ A i
    have hs : ∀ i, i ∈ s ↔ x ∈ A i := by simp [s]
    calc
      _ = ∑ i ∈ s, (1 : ℚ) / (A i).card :=
        (Finset.sum_subtype s hs (fun i => (1 : ℚ) / (A i).card)).symm
      _ = _ := Finset.sum_filter _ _
  have hn : (Fintype.card X : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := X)).ne'
  have hsum : (∑ x, weight A x) ≤ ∑ _x : X, (k : ℚ) / Fintype.card X := by
    calc
      _ = ∑ x, ∑ i, if x ∈ A i then (1 : ℚ) / (A i).card else 0 :=
        Fintype.sum_congr _ _ heq
      _ = ∑ i, ∑ x, if x ∈ A i then (1 : ℚ) / (A i).card else 0 := Finset.sum_comm
      _ ≤ ∑ _i : I, (1 : ℚ) := Finset.sum_le_sum fun i _ => contribution (A i)
      _ = (Fintype.card I : ℚ) := by simp
      _ ≤ (k : ℚ) := by exact_mod_cast hk
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩

/-- At a point of weight at most 1/8, each incident set has at least eight
points. Deleting this point increases each reciprocal by a factor at most 8/7. -/
private theorem after_deletion [Fintype I] {A : I → Finset X} {x : X} {r : ℚ}
    (hx : weight A x ≤ r) (hr : r ≤ 1 / 8) :
    (∀ i, (deleted A x i).Nonempty) ∧ mass (deleted A x) ≤ (8 / 7) * r := by
  have hterm (i : {i // x ∈ A i}) :
      (deleted A x i).Nonempty ∧
        (1 : ℚ) / (deleted A x i).card ≤ (8 / 7) * (1 / (A i.val).card) := by
    have hp : (0 : ℚ) < (A i.val).card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, i.property⟩)
    have hi : (1 : ℚ) / (A i.val).card ≤ weight A x := by
      unfold weight
      exact Finset.single_le_sum (f := fun j : {j // x ∈ A j} => (1 : ℚ) / (A j.val).card)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    have h8 : (8 : ℚ) ≤ (A i.val).card := by
      simpa only [one_mul] using
        (div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 8)).mp (hi.trans (hx.trans hr))
    have he : ((deleted A x i).card : ℚ) + 1 = (A i.val).card := by
      unfold deleted
      exact_mod_cast Finset.card_erase_add_one i.property
    have hepos : (0 : ℚ) < (deleted A x i).card := by linarith only [h8, he]
    constructor
    · apply Finset.card_pos.mp
      exact_mod_cast hepos
    · rw [← mul_div_assoc, div_le_div_iff₀ hepos hp]
      linarith only [h8, he]
  refine ⟨fun i => (hterm i).1, ?_⟩
  calc
    mass (deleted A x) ≤ (8 / 7) * weight A x := by
      rw [weight, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hterm i).2
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)

private theorem size_bounds {n k : ℕ} (hn : 0 < n) (hk : (8 * k)^3 ≤ n^2) :
    (k : ℚ) / n ≤ 1 / 8 ∧
    (n : ℚ) * ((8 / 7) * ((k : ℚ) / n))^3 ≤ 1 / 343 := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hkn : 8 * k ≤ n :=
    (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
      (hk.trans (Nat.pow_le_pow_right hn (by decide)))
  constructor
  · rw [div_le_div_iff₀ hp (by norm_num), mul_comm, one_mul]
    exact_mod_cast hkn
  · have hc : (8 * (k : ℚ))^3 ≤ (n : ℚ)^2 := by exact_mod_cast hk
    field_simp
    linarith only [hc]

private theorem small_numeric {n r u v : ℚ}
    (hn : 0 ≤ n) (hr : r ≤ 1 / 8) (hc : n * ((8 / 7) * r)^3 ≤ 1 / 343)
    (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) (hu : u ≤ (8 / 7) * r) (hv : v ≤ (8 / 7) * r) :
    3 * (u + v) + 8 * n * u * v * max u v < 1 := by
  let t := (8 / 7) * r
  have ht : 0 ≤ t := hu₀.trans hu
  have hm : max u v ≤ t := max_le hu hv
  have hprod : 8 * n * u * v * max u v ≤ 8 * n * t^3 := by
    calc
      _ ≤ 8 * n * t * t * t := by gcongr
      _ = _ := by ring
  have hlin : u + v ≤ 2 / 7 := by linarith only [hr, hu, hv]
  change n * t^3 ≤ 1 / 343 at hc
  linarith only [hlin, hprod, hc]

private theorem nonneg_mass {Y : Type} [Fintype I] (A : I → Finset Y) : 0 ≤ mass A :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- If π x = y, swap the images of x and an unused left point a.
Every selected edge out of a point other than x survives. -/
private theorem avoid_by_swap (π : Equiv.Perm X) (D : Finset X) (x y a : X)
    (hax : a ≠ x) (ha : a ∉ D) :
    ∃ σ : Equiv.Perm X, σ x ≠ y ∧ ∀ b ∈ D, b ≠ x → σ b = π b := by
  by_cases hxy : π x = y
  · refine ⟨(Equiv.swap x a).trans π, ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, ← hxy]
      exact π.injective.ne hax
    · intro b hb hbx
      have hba : b ≠ a := by
        rintro rfl
        exact ha hb
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hbx hba]
  · exact ⟨π, hxy, fun _ _ _ => rfl⟩

/-- Apply the hitting lemma on the n−1 remaining points of each shore.
The lifted permutation reserves x ↦ y. Swapping this image with that of an
unused left point avoids the pair (x,y) and keeps every hit. -/
theorem obstruct : HitBound → Obstruct := by
  intro hit X I J instX decX instI instJ A B k hn hk hI hJ covA covB
  have hn' : 0 < Fintype.card X := lt_of_lt_of_le (by decide : 0 < 2) hn
  let : Nonempty X := Fintype.card_pos_iff.mp hn'
  obtain ⟨hr, hc⟩ := size_bounds hn' hk
  obtain ⟨x, hx⟩ := low_weight A hI
  obtain ⟨y, hy⟩ := low_weight B hJ
  obtain ⟨i₀, hi₀⟩ := covA x
  obtain ⟨j₀, hj₀⟩ := covB y
  let : Nonempty {i // x ∈ A i} := ⟨⟨i₀, hi₀⟩⟩
  let : Nonempty {j // y ∈ B j} := ⟨⟨j₀, hj₀⟩⟩
  obtain ⟨hA, hu⟩ := after_deletion hx hr
  obtain ⟨hB, hv⟩ := after_deletion hy hr
  have hs : Small (deleted A x) (deleted B y) :=
    small_numeric (by positivity) hr hc (nonneg_mass _) (nonneg_mass _) hu hv
  obtain ⟨π, D, _reserved, _unused, hits, free, _⟩ :=
    hitDeleted hit x y (deleted A x) (deleted B y) hn hA hB
      (fun _ => Finset.notMem_erase _ _) (fun _ => Finset.notMem_erase _ _) hs
  obtain ⟨a, ha⟩ := free ⟨i₀, hi₀⟩
  obtain ⟨haA, haD⟩ := Finset.mem_sdiff.mp ha
  have hax : a ≠ x := (Finset.mem_erase.mp haA).1
  obtain ⟨σ, hxy, keep⟩ := avoid_by_swap π D x y a hax haD
  refine ⟨x, y, σ, hxy, ?_⟩
  intro i j hi hj
  obtain ⟨b, hbD, hbA, hbB⟩ := hits ⟨i, hi⟩ ⟨j, hj⟩
  obtain ⟨hbx, hb⟩ := Finset.mem_erase.mp hbA
  refine ⟨b, hb, ?_⟩
  rw [keep b hbD hbx]
  exact (Finset.mem_erase.mp hbB).2

end
end GL
