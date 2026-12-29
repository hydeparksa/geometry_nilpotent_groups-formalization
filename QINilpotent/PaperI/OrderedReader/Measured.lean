module

public import QINilpotent.PaperI.OrderedRay.Span

/-! The coordinates on the image of the missing block are measured. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}

theorem read_measured (F : Transport.Frame T ι) (k : Axis F) :
    read F k ∈ T.common.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro x hx
  have zero : (block F).rangeRestrict x = 0 := by
    refine Subtype.ext (funext fun j => funext fun l => ?_)
    change block F x j l = 0
    rw [block_apply,remainder_radical F (first_le_radical T (T.common_le_first hx))]
    exact T.mem_common.mp hx _ _
  rw [read,LinearMap.comp_apply,zero,map_zero]

end Ordered

end QINilpotent.PaperI
