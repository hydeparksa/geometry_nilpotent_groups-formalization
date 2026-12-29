module

public import QINilpotent.PaperI.CubicLimit.Theorem

/-! The intrinsic lower central series in the coordinates of a matched subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {K : Subgroup R}

open LieSubmodule

theorem next_term (j : ℕ) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I J : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule),
    (series (restrict Q mK) j).map I.toSubmodule.subtype = J.toSubmodule →
    (series (restrict Q mK) (j+1)).map I.toSubmodule.subtype = (⁅I,J⁆).toSubmodule := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I J mK h
  apply le_antisymm
  · rw [series_succ,Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨x,y,hy,rfl⟩
    change ((mK.restrict Q.smooth).ad x y).val ∈ ⁅I,J⁆
    rw [mK.restrict_ad]
    exact lie_mem_lie x.property (show y.val ∈ J.toSubmodule from h ▸
      Submodule.mem_map_of_mem hy)
  · rw [lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := h.ge (show y ∈ J.toSubmodule from hy)
    exact ⟨_,(intrinsic (restrict Q mK)).lower ⟨x,hx⟩ hz,
      mK.restrict_ad Q.smooth ⟨x,hx⟩ z⟩

end QINilpotent.PaperI.Geometry
