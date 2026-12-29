import DModel

/-! Select states reached after one left letter to bound the total state count.
Neither trimness nor a unique initial state is needed. -/

namespace DGap

variable {σ : Type} (A : NFA Sym σ)

/-- The actual right letters readable to acceptance after a middle letter. -/
def D (s : σ) (p : Perm) : Set X :=
  {y | [mid p, right y] ∈ A.acceptsFrom {s}}

def allowed (S : Set X) : Prop := S = ∅ ∨ ∃ z, S = {y | y ≠ z}

def Restricted : Prop :=
  ∀ (x : X) (s : σ), s ∈ A.eval [left x] → ∀ p : Perm, allowed (D A s p)

/-- Splicing a prefix and a suffix cannot give a forbidden triple. -/
theorem excludes (hA : A.accepts = lang) (x : X) (s : σ)
    (hs : s ∈ A.eval [left x]) (p : Perm) : p x ∉ D A s p := by
  intro h
  have hw : [left x, mid p, right (p x)] ∈ A.accepts :=
    (first_letter A _ _).mpr ⟨s, hs, h⟩
  rw [hA, triple] at hw
  exact hw rfl

/-- Every left letter has a successful continuation through some state,
even for a prescribed middle letter. -/
theorem useful (hA : A.accepts = lang) (x : X) (p : Perm) :
    ∃ s ∈ A.eval [left x], (D A s p).Nonempty := by
  obtain ⟨y, hy⟩ := exists_ne (p x)
  have hw : [left x, mid p, right y] ∈ A.accepts := by
    rw [hA, triple]
    exact hy
  obtain ⟨s, hs, h⟩ := (first_letter A _ _).mp hw
  exact ⟨s, hs, y, h⟩

/-- Two routes to a common state with a nonzero allowed slice
force the two forbidden right letters to coincide. -/
theorem unique_left (hA : A.accepts = lang) (x x' : X) (s : σ) (p : Perm)
    (hs : s ∈ A.eval [left x]) (hs' : s ∈ A.eval [left x'])
    (hn : (D A s p).Nonempty) (hc : allowed (D A s p)) : x = x' := by
  rcases hc with he | ⟨z, he⟩
  · exact (hn.ne_empty he).elim
  have h := excludes A hA x s hs p
  have h' := excludes A hA x' s hs' p
  rw [he, Set.mem_ofPred_eq, not_not] at h h'
  exact p.injective (h.trans h'.symm)

/-- It suffices to restrict just the identity letter. The selected states
are both reachable and useful. -/
theorem lower_identity [Fintype σ] (hA : A.accepts = lang)
    (hc : ∀ (x : X) (s : σ), s ∈ A.eval [left x] →
      allowed (D A s (Equiv.refl X))) :
    262144 ≤ Fintype.card σ := by
  choose f hf using fun x => useful A hA x (Equiv.refl X)
  have hi : Function.Injective f := by
    intro x x' he
    have hs' : f x ∈ A.eval [left x'] := he.symm ▸ (hf x').1
    exact unique_left A hA x x' (f x) (Equiv.refl X)
      (hf x).1 hs' (hf x).2 (hc x (f x) (hf x).1)
  simpa only [X, Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem lower [Fintype σ] (hA : A.accepts = lang) (hc : Restricted A) :
    262144 ≤ Fintype.card σ :=
  lower_identity A hA fun x s hs => hc x s hs (Equiv.refl X)

end DGap

#print DGap.D
#print DGap.allowed
#print DGap.Restricted
#check @DGap.excludes
#print axioms DGap.excludes
#check @DGap.useful
#print axioms DGap.useful
#check @DGap.unique_left
#print axioms DGap.unique_left
#check @DGap.lower_identity
#print axioms DGap.lower_identity
#check @DGap.lower
#print axioms DGap.lower
