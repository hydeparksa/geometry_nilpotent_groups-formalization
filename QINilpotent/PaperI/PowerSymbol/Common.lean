module

public import QINilpotent.PaperI.FlagLimit.Kernels
public import QINilpotent.PaperI.PathAlgebra.Coordinates
public import QINilpotent.PaperI.EstimateCharacter.Powers

/-! The component in the common kernel is removed within the weight-one layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open PaperII.Weak Estimates PaperII.FiniteType

variable {U Z ι κ τ : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} (f : Flag.Frame t κ)

noncomputable def dismissed : U →ₗ[ℝ] U :=
  (LinearMap.id - outside t.common).comp
    (f.e.constr ℝ fun k => if f.w k = 1 then f.e k else 0)

noncomputable def kept : U →ₗ[ℝ] U := LinearMap.id - dismissed f

noncomputable def reading (k : κ) : Dual ℝ U := (f.e.coord k).comp (kept f)

theorem dismissed_mem (x : U) : dismissed f x ∈ t.common := inside _ _

theorem dismissed_of_mem {x : U} (h : x ∈ t.common) : dismissed f x = x := by
  let L := f.e.constr ℝ fun k => if f.w k = 1 then f.e k else 0
  have E : f.layer 1 ≤ LinearMap.ker (L - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change f.w k = 1 at hk
    simp [LinearMap.mem_ker,L,hk]
  have e : L x = x := sub_eq_zero.mp (E (f.first_le (t.common_le_first h)))
  change L x - outside t.common (L x) = _
  rw [e,outside_kill h,sub_zero]

theorem dismissed_kept (x : U) : dismissed f (kept f x) = 0 := by
  change dismissed f (x - dismissed f x) = 0
  rw [map_sub,dismissed_of_mem f (dismissed_mem f x),sub_self]

theorem kept_kills {x : U} (h : x ∈ t.common) : kept f x = 0 :=
  sub_eq_zero.mpr (dismissed_of_mem f h).symm

theorem dismissed_low {k : κ} (h : f.w k ≠ 1) : dismissed f (f.e k) = 0 := by
  simp [dismissed,h]

theorem kept_layer {s : ℚ} {x : U} (h : x ∈ f.layer s) : kept f x ∈ f.layer s := by
  by_cases a : s = 1
  · subst s
    exact (f.layer 1).sub_mem h (f.first_le (t.common_le_first (dismissed_mem f x)))
  have E : f.layer s ≤ LinearMap.ker (dismissed f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact dismissed_low f ((show f.w k = s from hk).trans_ne a)
  have e : dismissed f x = 0 := E h
  simpa only [kept,LinearMap.sub_apply,LinearMap.id_apply,e,sub_zero] using h

end QINilpotent.PaperI.Powers
