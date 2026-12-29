import DModel
import UpperBuild

/-! Realize a single fixed GL rule by a single NFA on the full alphabet. -/

namespace DGap

def graph (p : Perm) (x y : X) : Prop := y = p x

theorem graph_degree (p : Perm) : «GL».Degree (graph p) 1 := by
  constructor
  · intro x
    have h : «GL».pts (graph p x) = {p x} := by
      ext y
      rw [«GL».mem_pts, Finset.mem_singleton]
      rfl
    rw [h, Finset.card_singleton]
  · intro y
    have h : «GL».pts (fun x => graph p x y) = {p.symm y} := by
      ext x
      rw [«GL».mem_pts, Finset.mem_singleton]
      exact eq_comm.trans p.eq_symm_apply.symm
    rw [h, Finset.card_singleton]

abbrev St (a b : ℕ) := Unit ⊕ (Fin a ⊕ (Fin b ⊕ Unit))

theorem card_st (a b : ℕ) : Fintype.card (St a b) = a + b + 2 := by
  simp only [St, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

section Rules
variable {a b : ℕ}

def src : St a b := .inl ()
def onL (i : Fin a) : St a b := .inr (.inl i)
def onR (j : Fin b) : St a b := .inr (.inr (.inl j))
def dst : St a b := .inr (.inr (.inr ()))

variable (L : X → Fin a → Prop) (M : (X → X → Prop) → Fin a → Fin b → Prop)
    (U : X → Fin b → Prop)

/-- Exactly the three kinds of edges. The permutation labels only the middle edge. -/
inductive Edge : St a b → Sym → St a b → Prop
  | first (x i) : L x i → Edge src (left x) (onL i)
  | middle (p i j) : M (graph p) i j → Edge (onL i) (mid p) (onR j)
  | last (y j) : U y j → Edge (onR j) (right y) dst

def machine : NFA Sym (St a b) where
  start := {src}
  accept := {dst}
  step s c := {t | Edge L M U s c t}

private theorem consume (s : St a b) (c : Sym) (w : List Sym) :
    c :: w ∈ (machine L M U).acceptsFrom {s} ↔
      ∃ t, Edge L M U s c t ∧ w ∈ (machine L M U).acceptsFrom {t} :=
  from_cons _ _ _ _

private theorem finish (s : St a b) :
    [] ∈ (machine L M U).acceptsFrom {s} ↔ s = dst := by
  rw [NFA.nil_mem_acceptsFrom]
  simp [machine]

/-- Decomposing a successful run determines both the length and every tag. -/
theorem machine_correct (h : «GL».Correct {R | «GL».Degree R 1} L M U) :
    (machine L M U).accepts = lang := by
  ext w
  change w ∈ (machine L M U).acceptsFrom {src} ↔ w ∈ lang
  constructor
  · intro hw
    cases w with
    | nil => cases (finish L M U src).mp hw
    | cons c w =>
      obtain ⟨t, he, hw⟩ := (consume L M U src c w).mp hw
      cases he with
      | first x i hi =>
        cases w with
        | nil => cases (finish L M U (onL i)).mp hw
        | cons d w =>
          obtain ⟨t, he, hw⟩ := (consume L M U (onL i) d w).mp hw
          cases he with
          | middle p _ j hij =>
            cases w with
            | nil => cases (finish L M U (onR j)).mp hw
            | cons e w =>
              obtain ⟨t, he, hw⟩ := (consume L M U (onR j) e w).mp hw
              cases he with
              | last y _ hj =>
                cases w with
                | nil =>
                  exact ⟨x, p, y, rfl, (h (graph p) (graph_degree p) x y).mpr
                    ⟨i, j, hi, hij, hj⟩⟩
                | cons f u =>
                  obtain ⟨_, hf, _⟩ := (consume L M U dst f u).mp hw
                  cases hf
  · rintro ⟨x, p, y, rfl, hne⟩
    obtain ⟨i, j, hi, hij, hj⟩ := (h (graph p) (graph_degree p) x y).mp hne
    refine (consume L M U _ _ _).mpr ⟨onL i, .first x i hi, ?_⟩
    refine (consume L M U _ _ _).mpr ⟨onR j, .middle p i j hij, ?_⟩
    exact (consume L M U _ _ _).mpr ⟨dst, .last y j hj, (finish L M U dst).mpr rfl⟩

end Rules

theorem upper :
    ∃ (a b : ℕ) (A : NFA Sym (St a b)),
      a ≤ 8192 ∧ b ≤ 65536 ∧ Fintype.card (St a b) = a + b + 2 ∧
      Fintype.card (St a b) ≤ 73730 ∧ A.accepts = lang := by
  have hn : Fintype.card X = 64 ^ 3 := Fintype.card_fin 262144
  obtain ⟨a, b, L, M, U, ha, hb, hsum, h⟩ := «GL».upperExample X hn
  refine ⟨a, b, machine L M U, ha, hb, card_st a b, ?_, machine_correct L M U h⟩
  rw [card_st]
  exact hsum

end DGap

#print DGap.graph
#print DGap.St
#print DGap.src
#print DGap.onL
#print DGap.onR
#print DGap.dst
#print DGap.Edge
#print DGap.machine
#check DGap.graph_degree
#print axioms DGap.graph_degree
#check DGap.card_st
#print axioms DGap.card_st
#check @DGap.machine_correct
#print axioms DGap.machine_correct
#check DGap.upper
#print axioms DGap.upper
