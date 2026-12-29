module

public import QINilpotent.PaperI.MarkSmall.ClassTwo
public import QINilpotent.Common.Congruence

/-! The mean modulo the second intrinsic term is onto by nilpotent generation. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]

structure FirstMap (e : ExpChart G L) (A : L →ₗ[ℝ] H) (N : LieIdeal ℝ H) : Prop where
  curv : ∀ a b, A (e.ad a b) - ⁅A a,A b⁆ ∈ second N
  first : ∀ y, ∃ a, y - A a ∈ layer H 1

namespace FirstMap
variable (h : FirstMap e A N)

noncomputable def image : LieSubalgebra ℝ H where
  toSubmodule := LinearMap.range A ⊔ (second N).toSubmodule
  lie_mem' := by
    intro x y hx hy
    obtain ⟨_,⟨a,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨_,⟨b,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    refine Submodule.mem_sup.mpr ⟨A (e.ad a b),⟨_,rfl⟩,
      -(A (e.ad a b) - ⁅A a,A b⁆) + ⁅A a,w⁆ - ⁅A b + w,v⁆,?_,?_⟩
    · exact (second N).sub_mem ((second N).add_mem ((second N).neg_mem (h.curv a b))
        ((second N).lie_mem hw)) ((second N).lie_mem hv)
    · rw [← lie_skew (A b + w) v,add_lie (A a) v,lie_add (A a)]
      abel

include h in
theorem onto [LieModule.IsNilpotent H H] (y : H) : ∃ a, y - A a ∈ second N := by
  have hh : ∀ y, y ∈ h.image := by
    apply generate
    intro z
    obtain ⟨a,ha⟩ := h.first z
    exact Submodule.mem_sup.mpr ⟨A a,Submodule.mem_sup_left ⟨a,rfl⟩,_,ha,add_sub_cancel _ _⟩
  obtain ⟨_,⟨a,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp (hh y)
  exact ⟨a,by rw [add_sub_cancel_left]; exact hv⟩

end FirstMap

end QINilpotent.PaperI.Mark
