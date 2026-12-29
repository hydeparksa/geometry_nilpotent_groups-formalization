module

public import QINilpotent.PaperI.SmoothWord.Monomials

/-! The vector space spanned by all axes has finite dimension. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

variable [FiniteDimensional ℝ L]

theorem finite_box : FiniteDimensional ℝ (box C) := by
  let V (i : Fin c) := LinearMap.range (mono (L := L) i)
  have : Module.Finite ℝ (⨆ i, V i : Submodule ℝ (ℝ → L)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_iSup V fun _ => Submodule.fg_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ i, V i)
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n,y,hy,rfl⟩
  by_cases hn : n < c
  · exact (le_iSup V ⟨n,hn⟩) (show mono n y ∈ V ⟨n,hn⟩ from ⟨y,rfl⟩)
  · have h := C.nested (le_of_not_gt hn) hy
    rw [C.stop,Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _

def axes (e : ExpChart G L) := {v | Axis e v}

include C in
theorem finite_axes : FiniteDimensional ℝ (Submodule.span ℝ (axes e)) := by
  have := finite_box C
  apply Submodule.finiteDimensional_of_le (S₂ := box C)
  exact Submodule.span_le.mpr fun _ hv => Axis.mem C hv

end QINilpotent.PaperI.Window
