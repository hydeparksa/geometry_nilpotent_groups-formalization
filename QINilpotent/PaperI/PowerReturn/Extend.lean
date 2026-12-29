module

public import QINilpotent.PaperI.PowerReturn.Physical

/-! Allow two prescribed short directions in addition to the spanning family. Repetitions cause no difficulty. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

theorem spanning_list {X Y Z : L} {N : Submodule ℝ L} (hy : Y ∈ N) (hx : X ∈ N)
    (hz : Z ∈ N) :
    ∃ (n : ℕ) (u : Option (Option (Option (Fin n))) → L),
      (∀ j, u j ∈ N) ∧ N ≤ Submodule.span ℝ (range u) ∧ u none = Y ∧
        u (some none) = X ∧ u (some (some none)) = Z := by
  let v := finBasis ℝ N
  let u : Option (Option (Option (Fin (finrank ℝ N)))) → L
    | none => Y
    | some none => X
    | some (some none) => Z
    | some (some (some j)) => (v j).val
  refine ⟨_,u,?_,?_,rfl,rfl,rfl⟩
  · rintro (_|_|_|j)
    · exact hy
    · exact hx
    · exact hz
    exact (v j).property
  intro t ht
  exact basis_first v N.subtype (Submodule.span ℝ (range u))
    (fun j => Submodule.subset_span (mem_range.mpr ⟨some (some (some j)),rfl⟩))
    ⟨t,ht⟩

end QINilpotent.PaperI.Powers
