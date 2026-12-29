module

public import QINilpotent.PaperI.MovingFlow.Average

/-! Inversion and relative changes on the observed quotient. Its kernel is allowed to be zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    (J A : Module.End ℝ V)

structure Consistent : Prop where
  tri : Triangular f A
  common : ∀ x ∈ τ.common, J (A x) = J x

variable {f J A} {B : Module.End ℝ V} [Fintype ι]

theorem Consistent.inverse {U : V ≃ₗ[ℝ] V} (h : Consistent f J U.toLinearMap) :
    Consistent f J U.symm.toLinearMap := by
  refine ⟨h.tri.inverse,fun x hx => ?_⟩
  have he := h.common _ (h.tri.inverse.common hx)
  exact he.symm.trans (congrArg J (U.apply_symm_apply x))

theorem Consistent.relative (h : Consistent f J A) (b : Consistent f J B)
    (proj : Projects f J) : Raises f (changeBy J A B) := by
  refine proj.raises h.tri b.tri fun x hx => ?_
  rw [changeBy_apply,map_sub,h.common _ (b.tri.common hx),b.common x hx,sub_self]

omit [Fintype ι] in
theorem Consistent.descends (h : Consistent f J A) (proj : Projects f J) {x y : V}
    (eq : J x = J y) : J (A x) = J (A y) := by
  have hz : J (x-y) = 0 := by rw [map_sub,eq,sub_self]
  have hc := proj (x-y)
  rw [hz,sub_zero] at hc
  have he := (h.common _ hc).trans hz
  rwa [map_sub,map_sub,sub_eq_zero] at he

omit [Fintype ι] in
theorem Consistent.one : Consistent f J 1 := ⟨.one,fun _ _ => rfl⟩

end QINilpotent.PaperI.Moving
