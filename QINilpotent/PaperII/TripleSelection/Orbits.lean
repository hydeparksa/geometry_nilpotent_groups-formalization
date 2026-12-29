module

public import QINilpotent.PaperII.TripleSelection.Coordinates

/-! At every height the non-zero internal weights occur by entire short or long orbits. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre Table

variable {A : Datum (Option (Fin 2))} {p : Ramp (Fin 2)} {θ v : Fin 2 → ℤ}
    {σ : (Option (Fin 2) → ℤ) → Prop} {a b : Option (Fin 2) → ℤ} {j : ℤ}
    {F₀ F₁ : Finset (Option (Fin 2) → ℤ)}
namespace TripleRow
variable (d : TripleRow A p θ)
include d

theorem upper (s : Support A σ) (h : σ (offset (centre θ j) v)) : v = 0 ∨ v ∈ rootsG := by
  cases d
  · exact allowedS s (j := j) h
  exact allowedL s (j := j) h

theorem real (s : Support A σ) (h : σ (offset (centre θ j) v)) (n : v ≠ 0) :
    RealDegree A (offset (centre θ j) v) := by
  cases d
  · exact realS s (j := j) h n
  exact realL s (j := j) h n

theorem short_iff (s : Support A σ) (j : ℤ) (h : v ∈ shortG) :
    σ (offset (centre θ j) v) ↔ σ (offset (centre θ j) ![2,1]) := by
  cases d
  · exact orbitS.iff s (zeroS j) h
  exact orbitLShort.iff s (zeroL j) h

theorem long_iff (s : Support A σ) (j : ℤ) (h : v ∈ longG) :
    σ (offset (centre θ j) v) ↔ σ (offset (centre θ j) ![3,2]) := by
  cases d
  · exact orbitSLong.iff s (zeroS j) h
  exact orbitL.iff s (zeroL j) h

end TripleRow

end QINilpotent.PaperII.Higher
