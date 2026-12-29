module

public import QINilpotent.PaperII.Neutral.Cancel
public import QINilpotent.PaperII.Neutral.Line

/-! Inserting the whole positive frame. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}

noncomputable def pile (n : ℕ) : {s : ℕ} → (Fin s → L) → Chain L n →ₗ[ℝ] Chain L (n+s)
  | 0, _ => LinearMap.id
  | s+1, p => (insertAt (n+s) (p 0)).comp (pile n (Fin.tail p))

def nest (u : Fin n → L) : {s : ℕ} → (Fin s → L) → Fin (n+s) → L
  | 0, _ => u
  | _+1, p => Matrix.vecCons (p 0) (nest u (Fin.tail p))

theorem pile_nil (p : Fin 0 → L) (C : Chain L n) : pile n p C = C := rfl

theorem pile_step (p : Fin (s+1) → L) (C : Chain L n) :
    pile n p C = insertAt (n+s) (p 0) (pile n (Fin.tail p) C) := rfl

theorem pile_simple (p : Fin s → L) (u : Fin n → L) : pile n p (simple u) = simple (nest u p) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pile_step,ih,insert_simple]; rfl

theorem push_pile (A : L →L[ℝ] L) (p : Fin s → L) (C : Chain L n) :
    pushChain A _ (pile n p C) = pile n (A ∘ p) (pushChain A _ C) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    exact (push_insert A (p 0) (pile n (Fin.tail p) C)).trans
      (congrArg (insertAt (n+s) (A (p 0))) (ih (Fin.tail p)))

theorem pile_mem (hp : ∀ j, p j ∈ M) (hC : C ∈ part M n) : pile n p C ∈ part M (n+s) := by
  induction s with
  | zero => exact hC
  | succ s ih =>
    rw [pile_step]
    exact insert_mem (hp 0) (ih (fun j => hp j.succ))

omit [FiniteDimensional ℝ L] [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem nest_cases (u : Fin n → L) (p : Fin s → L) (i : Fin (n+s)) :
    (∃ j, nest u p i = p j) ∨ ∃ k, nest u p i = u k := by
  induction s with
  | zero => exact .inr ⟨i,rfl⟩
  | succ s ih =>
    cases i using Fin.cases with
    | zero => exact .inl ⟨0,rfl⟩
    | succ k =>
      rcases ih (Fin.tail p) k with ⟨j,h⟩|h
      · exact .inl ⟨j.succ,h⟩
      · exact .inr h

omit [FiniteDimensional ℝ L] [NormedAddCommGroup L] [NormedSpace ℝ L] in
theorem nest_contains (u : Fin n → L) (p : Fin s → L) (j : Fin s) :
    ∃ i, nest u p i = p j := by
  induction s with
  | zero => exact j.elim0
  | succ s ih =>
    cases j using Fin.cases with
    | zero => exact ⟨0,rfl⟩
    | succ l =>
      obtain ⟨k,h⟩ := ih (Fin.tail p) l
      exact ⟨k.succ,h⟩

end QINilpotent.PaperII.Neutral
