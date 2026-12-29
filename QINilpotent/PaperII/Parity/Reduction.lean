module

public import QINilpotent.PaperII.Parity.LastPair

/-! A word of bidegree (2m-1,2) must come from (2m-2,2), since the
first row ends at m. For m greater than two this predecessor is already
an unequal even-even Lie bidegree. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

def Generated (P : Multiset Degree) : Prop :=
  ∀ i j, (i,j) ∈ P → 1 < i+j → (i-1,j) ∈ P ∨ (i,j-1) ∈ P

theorem Edge.reduce (h : Edge P m) (g : Generated P) :
    Witnesses P ∨ (m = 2 ∧ (3,2) ∈ P) := by
  have two := h.length
  by_cases r : (2*(m:ℤ),2) ∈ P
  · exact Or.inl (witnesses h.diagonal (even_factor h.pos r (by omega)
      (Int.even_iff.mpr (by omega)) (by decide)))
  by_cases l : (2*(m:ℤ)-1,2) ∈ P
  · by_cases d : m = 2
    · exact Or.inr ⟨d,by simpa [d] using l⟩
    have low : (2*(m:ℤ)-1-1,2) ∈ P := by
      refine (g _ _ l (by omega)).resolve_right ?_
      rw [show (2:ℤ)-1 = 1 by decide,← count_eq_zero,h.row,ite_eq_right (by omega)]
    exact Or.inl (witnesses h.diagonal (even_factor h.pos low (by omega)
      (Int.even_iff.mpr (by omega)) (by decide)))
  exact Or.inl (witnesses h.diagonal ⟨2*(m:ℤ),2,by omega,Int.even_iff.mpr (by omega),
    by decide,by rw [h.corner l r]; decide⟩)

end QINilpotent.PaperII.Parity
