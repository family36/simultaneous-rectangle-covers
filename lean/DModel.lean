import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Perm

/-! The alphabet, the complete target language, and two consequences of
Mathlib's NFA semantics. No enumeration of the alphabet is required. -/

namespace DGap

abbrev X := Fin 262144
abbrev Perm := Equiv.Perm X
abbrev Sym := X ⊕ (Perm ⊕ X)

def left (x : X) : Sym := .inl x
def mid (p : Perm) : Sym := .inr (.inl p)
def right (y : X) : Sym := .inr (.inr y)

theorem finite_alphabet : Finite Sym := by infer_instance

def lang : Language Sym :=
  {w | ∃ (x : X) (p : Perm) (y : X), w = [left x, mid p, right y] ∧ y ≠ p x}

theorem triple (x : X) (p : Perm) (y : X) :
    [left x, mid p, right y] ∈ lang ↔ y ≠ p x := by
  constructor
  · rintro ⟨x', p', y', h, hne⟩
    simp only [left, mid, right, List.cons.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, _⟩
    exact hne
  · exact fun h => ⟨x, p, y, rfl, h⟩

variable {σ : Type} (A : NFA Sym σ)

/-- A word accepted from a set can start at a single member of the set. -/
theorem from_set (S : Set σ) (w : List Sym) :
    w ∈ A.acceptsFrom S ↔ ∃ s ∈ S, w ∈ A.acceptsFrom {s} := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨s, hs, hsf⟩ := NFA.mem_evalFrom_iff_exists.mp h
    exact ⟨s, hs, f, hf, hsf⟩
  · rintro ⟨s, hs, f, hf, hsf⟩
    exact ⟨f, hf, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hs, hsf⟩⟩

theorem from_cons (s : σ) (c : Sym) (w : List Sym) :
    c :: w ∈ A.acceptsFrom {s} ↔ ∃ t ∈ A.step s c, w ∈ A.acceptsFrom {t} := by
  rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, from_set]

/-- Split at the first letter, allowing a set of initial states. -/
theorem first_letter (c : Sym) (w : List Sym) :
    c :: w ∈ A.accepts ↔ ∃ s ∈ A.eval [c], w ∈ A.acceptsFrom {s} := by
  rw [NFA.accepts_eq_acceptsFrom_start, NFA.cons_mem_acceptsFrom, NFA.eval_singleton, from_set]

end DGap

#print DGap.X
#print DGap.Perm
#print DGap.Sym
#print DGap.left
#print DGap.mid
#print DGap.right
#print DGap.lang
#print NFA
#print NFA.stepSet
#print NFA.evalFrom
#print NFA.eval
#print NFA.acceptsFrom
#print NFA.accepts
#check DGap.finite_alphabet
#print axioms DGap.finite_alphabet
#check DGap.triple
#print axioms DGap.triple
#check @DGap.from_set
#print axioms DGap.from_set
#check @DGap.from_cons
#print axioms DGap.from_cons
#check @DGap.first_letter
#print axioms DGap.first_letter
