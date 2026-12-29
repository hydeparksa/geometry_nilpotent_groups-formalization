module

public import QINilpotent.PaperI.ChoiceCentre.Translation

/-! Every prescribed generating section allows a bracket splitting whose central correction vanishes there. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (law : smoothLaw e)

theorem horizontal_section :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∀ D : Submodule ℝ L, IsCompl (layer L 1).toSubmodule D →
      ∃ s : L →ₗ[ℝ] Chains L, (∀ z, boundary e (s (boundary e z)) = boundary e z) ∧
        ∀ x ∈ D, s x = 0 := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  intro _ _ D compl
  let W := (layer L 1).toSubmodule
  have within (z : Chains L) : boundary e z ∈ W := by
    rw [boundary,read_apply]
    exact W.sum_mem fun i _ => W.smul_mem _ (bracket_mem i.1 i.2)
  obtain ⟨r,hr⟩ := split_boundary (boundary e)
  refine ⟨r.comp (W.projection D compl),fun z => ?_,fun x hx => ?_⟩
  · have eq : W.projection D compl (boundary e z) = boundary e z :=
      Submodule.projection_apply_left compl ⟨_,within z⟩
    rw [LinearMap.comp_apply,eq,hr]
  have eq : W.projection D compl x = 0 := Submodule.projection_apply_right compl ⟨x,hx⟩
  rw [LinearMap.comp_apply,eq,map_zero]

end QINilpotent.PaperI.Choices
