import DLower

/-! The inputs to these lemmas are concrete local conditions, not a
claim about which algorithm a text specifies. A bitmap is represented by
its support. The symbol set for a one-letter bitmap is the full Sym. -/

namespace DGap

def oneQuot (a b : Sym) : Set Sym := {c | [a, b, c] ∈ lang}

def missing (z : X) : Set Sym := {c | ∃ y, c = right y ∧ y ≠ z}

theorem right_missing (z y : X) : right y ∈ missing z ↔ y ≠ z := by
  simp [missing, right]

theorem good_prefix (x : X) (p : Perm) :
    oneQuot (left x) (mid p) = missing (p x) := by
  ext c
  constructor
  · rintro ⟨x', p', y, he, hne⟩
    simp only [left, mid, List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
    rcases he with ⟨rfl, rfl, rfl, _⟩
    exact ⟨y, rfl, hne⟩
  · rintro ⟨y, rfl, hne⟩
    exact (triple x p y).mpr hne

/-- A nonzero quotient determines the two prefix tags, so every other
two-letter prefix gives the zero bitmap. -/
theorem prefix_cases (a b : Sym) :
    oneQuot a b = ∅ ∨ ∃ x p, a = left x ∧ b = mid p ∧ oneQuot a b = missing (p x) := by
  by_cases h : oneQuot a b = ∅
  · exact Or.inl h
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr h
  rcases hc with ⟨x, p, y, he, _⟩
  simp only [List.cons.injEq] at he
  rcases he with ⟨rfl, rfl, rfl, _⟩
  exact Or.inr ⟨x, p, rfl, rfl, good_prefix x p⟩

def Original (C : Set Sym) : Prop := C = ∅ ∨ ∃ a b, C = oneQuot a b

theorem original_iff (C : Set Sym) : Original C ↔ C = ∅ ∨ ∃ z, C = missing z := by
  constructor
  · rintro (he | ⟨a, b, rfl⟩)
    · exact Or.inl he
    rcases prefix_cases a b with he | ⟨x, p, _, _, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨p x, he⟩
  · rintro (he | ⟨z, rfl⟩)
    · exact Or.inl he
    exact Or.inr ⟨left z, mid (Equiv.refl X), (good_prefix z (Equiv.refl X)).symm⟩

theorem original_allowed {C : Set Sym} (hc : Original C) :
    allowed {y | right y ∈ C} := by
  rcases (original_iff C).mp hc with rfl | ⟨z, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨z, Set.ext (right_missing z)⟩

variable {σ : Type} (A : NFA Sym σ)

/-- A one-letter label is tested by an actual edge to an accepting state.
Only successors at the indicated position are constrained. -/
def LastEdges (s : σ) (p : Perm) (u : σ → Set Sym) : Prop :=
  ∀ t ∈ A.step s (mid p), ∀ a : Sym,
    a ∈ u t ↔ ∃ f ∈ A.step t a, f ∈ A.accept

/-- The union of all the labels indexed by T equals the proposed slice. -/
def ExactOR (T : Set σ) (u : σ → Set Sym) (C : Set Sym) : Prop :=
  ∀ a : Sym, a ∈ C ↔ ∃ t ∈ T, a ∈ u t

theorem read_labels {s : σ} {p : Perm} {u : σ → Set Sym}
    (hu : LastEdges A s p u) (y : X) :
    y ∈ D A s p ↔ ∃ t ∈ A.step s (mid p), right y ∈ u t := by
  change [mid p, right y] ∈ A.acceptsFrom {s} ↔ _
  rw [from_cons]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.nil_mem_acceptsFrom] at h
    exact ⟨t, ht, (hu t ht _).mpr h⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.nil_mem_acceptsFrom]
    exact (hu t ht _).mp h

/-- Exactness requires no assumption about the overall accepted language. -/
theorem slice_eq {s : σ} {p : Perm} {u : σ → Set Sym} {C : Set Sym}
    (hu : LastEdges A s p u) (ho : ExactOR (A.step s (mid p)) u C) :
    D A s p = {y | right y ∈ C} := by
  ext y
  exact (read_labels A hu y).trans (ho (right y)).symm

theorem restricted_of_exact (c : σ → Perm → Set Sym) (u : σ → Set Sym)
    (hc : ∀ (x : X) (s : σ), s ∈ A.eval [left x] → ∀ p : Perm,
      Original (c s p) ∧ LastEdges A s p u ∧ ExactOR (A.step s (mid p)) u (c s p)) :
    Restricted A := by
  intro x s hs p
  obtain ⟨h, hu, ho⟩ := hc x s hs p
  rw [slice_eq A hu ho]
  exact original_allowed h

/-- The actual transition set may contain extra states beyond a witnessing
subfamily. A zero slice still has no successors. -/
def WitnessOR (T : Set σ) (u : σ → Set Sym) (C : Set Sym) : Prop :=
  (C = ∅ → T = ∅) ∧ ∃ S ⊆ T, ExactOR S u C

/-- With only a witnessing subfamily, correctness at the reached state
rules out the sole additional right letter. -/
theorem slice_eq_of_witness (hA : A.accepts = lang) {x : X} {s : σ}
    (hs : s ∈ A.eval [left x]) {p : Perm} {u : σ → Set Sym} {C : Set Sym}
    (hc : Original C) (hu : LastEdges A s p u) (ho : WitnessOR (A.step s (mid p)) u C) :
    D A s p = {y | right y ∈ C} := by
  obtain ⟨hz, S, hS, hcov⟩ := ho
  have hsub : ∀ y, right y ∈ C → y ∈ D A s p := by
    intro y hy
    obtain ⟨t, ht, h⟩ := (hcov (right y)).mp hy
    exact (read_labels A hu y).mpr ⟨t, hS ht, h⟩
  ext y
  refine ⟨fun hy => ?_, hsub y⟩
  rcases (original_iff C).mp hc with he | ⟨z, he⟩
  · obtain ⟨t, ht, _⟩ := (read_labels A hu y).mp hy
    rw [hz he] at ht
    exact ht.elim
  · have hmiss : p x ∉ D A s p := excludes A hA x s hs p
    have hpx : p x = z := by
      by_contra hne
      exact hmiss (hsub (p x) (he.symm ▸ (right_missing z (p x)).mpr hne))
    change right y ∈ C
    rw [he, right_missing, ← hpx]
    intro h
    exact hmiss (h ▸ hy)

theorem restricted_of_witness (hA : A.accepts = lang) (c : σ → Perm → Set Sym)
    (u : σ → Set Sym) (hc : ∀ (x : X) (s : σ), s ∈ A.eval [left x] → ∀ p : Perm,
      Original (c s p) ∧ LastEdges A s p u ∧ WitnessOR (A.step s (mid p)) u (c s p)) :
    Restricted A := by
  intro x s hs p
  obtain ⟨h, hu, ho⟩ := hc x s hs p
  rw [slice_eq_of_witness A hA hs h hu ho]
  exact original_allowed h

end DGap

#print DGap.oneQuot
#print DGap.missing
#print DGap.Original
#print DGap.LastEdges
#print DGap.ExactOR
#print DGap.WitnessOR
#check DGap.good_prefix
#print axioms DGap.good_prefix
#check DGap.prefix_cases
#print axioms DGap.prefix_cases
#check DGap.original_iff
#print axioms DGap.original_iff
#check @DGap.read_labels
#print axioms DGap.read_labels
#check @DGap.slice_eq
#print axioms DGap.slice_eq
#check @DGap.restricted_of_exact
#print axioms DGap.restricted_of_exact
#check @DGap.slice_eq_of_witness
#print axioms DGap.slice_eq_of_witness
#check @DGap.restricted_of_witness
#print axioms DGap.restricted_of_witness
