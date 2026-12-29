module

public import QINilpotent.PaperI.InnerScaling.Second

/-! The first projection in the subgroup, extended linearly to the ambient space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} {K : Subgroup H} (mK : d.matches K N)

namespace Cocycle
variable (Q : Split (restrict D mK))

noncomputable def innerFirst := (Q.pr 0).comp (back N)

theorem innerFirst_mem {x : M} (hx : x ∈ N) :
    innerFirst D mK Q x = 0 ↔ x ∈ derived d N := by
  have he := restrict_second D mK (back N x)
  rw [back_val hx,Q.mem_iff] at he
  rw [← he]
  exact ⟨fun h i hi => by
    have hi0 : i = 0 := by omega
    rw [hi0]; exact h,fun h => h 0 (by decide)⟩

theorem innerFirst_kill (x : M) (hx : x ∈ derived d N) : innerFirst D mK Q x = 0 := by
  have h : derived d N ≤ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [← show ((mK.restrict D.smooth).ad ⟨a,ha⟩ ⟨b,hb⟩).val = d.ad a b from
      mK.restrict_ad D.smooth _ _]
    exact Subtype.property _
  exact (innerFirst_mem D mK Q (h hx)).mpr hx

theorem innerFirst_surj (y : N) : innerFirst D mK Q y.val = Q.pr 0 y := by
  rw [innerFirst,LinearMap.comp_apply,back_sub]

end Cocycle

end QINilpotent.PaperI.Scaling
