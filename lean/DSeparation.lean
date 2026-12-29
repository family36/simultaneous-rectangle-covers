import DUpper
import DLower

namespace DGap

/-- One unrestricted NFA works for all words. Every correct restricted
NFA for the very same language needs strictly more states. -/
theorem separation :
    ∃ (a b : ℕ) (M : NFA Sym (St a b)),
      a ≤ 8192 ∧ b ≤ 65536 ∧
      Fintype.card (St a b) = a + b + 2 ∧
      Fintype.card (St a b) ≤ 73730 ∧ M.accepts = lang ∧
      ∀ (σ : Type) [Fintype σ] (A : NFA Sym σ),
        A.accepts = lang → Restricted A →
        262144 ≤ Fintype.card σ ∧ Fintype.card (St a b) < Fintype.card σ := by
  obtain ⟨a, b, M, ha, hb, heq, hcap, hM⟩ := upper
  refine ⟨a, b, M, ha, hb, heq, hcap, hM, ?_⟩
  intro σ _ A hA hc
  have hlow := lower A hA hc
  exact ⟨hlow, lt_of_le_of_lt hcap (lt_of_lt_of_le (by decide : 73730 < 262144) hlow)⟩

end DGap

#check DGap.separation
#print axioms DGap.separation
set_option pp.explicit true in
#check DGap.separation
