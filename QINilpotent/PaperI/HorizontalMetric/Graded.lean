module

public import QINilpotent.PaperI.HorizontalMetric.Stratified
public import QINilpotent.PaperI.ScaleGraded.Generate
public import QINilpotent.PaperI.OrdinaryLayers.Layers

/-! The limit group of an ordinary splitting carries the required presentation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)

noncomputable def gradedScale (r : ℝ) (hr : 0 < r) : P.Point ≃* P.Point where
  toFun x := P.coord (P.dil r x.log)
  invFun x := P.coord (P.dil r⁻¹ x.log)
  left_inv x := congrArg P.coord (P.inv_cancel hr.ne' x.log)
  right_inv x := congrArg P.coord (P.cancel hr.ne' x.log)
  map_mul' x y := congrArg P.coord (P.graded r x.log y.log)

noncomputable def graded : Presentation P.chart (P.Layer 0).subtype c where
  central := P.central
  injective := Subtype.val_injective
  generate N first step := P.generate (fun x => first (P.project 0 x))
    (fun x => step (P.project 0 x))
  δ r := if hr : 0 < r then gradedScale P r hr else MulEquiv.refl _
  scale := by
    intro r hr v
    rw [dite_eq_left hr]
    change P.coord (P.dil r v.val) = P.coord (r • v.val)
    have h := P.dil_pr r 0 v.val
    rw [P.fix_layer 0 v,zero_add,pow_one] at h
    exact congrArg P.coord h
  continuous := by
    intro r hr
    rw [dite_eq_left hr]
    exact P.coord.continuous.comp
      ((P.dil r⁻¹).continuous_of_finiteDimensional.comp P.coord.symm.continuous)

theorem graded_scale {r : ℝ} (hr : 0 < r) (x : L) :
    (graded P).δ r (P.chart.exp x) = P.chart.exp (P.dil r x) := by
  simp only [graded,dite_eq_left hr]
  rfl

end QINilpotent.PaperI.Geometry
