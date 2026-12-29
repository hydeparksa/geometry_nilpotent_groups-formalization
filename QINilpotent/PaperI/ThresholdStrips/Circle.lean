module

public import QINilpotent.PaperI.ThresholdStrips.Deck
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.NumberTheory.Real.Irrational

/-! A measurable argument on a circle, and an ergodic rotation on the unit circle. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Circle
variable {p : ℝ} [Fact (0 < p)]

noncomputable def value (x : AddCircle p) : ℝ := (AddCircle.equivIoc p 0 x).val

theorem mem (x : AddCircle p) : value x ∈ Ioc 0 p := by
  have h : value x ∈ Ioc 0 (0+p) := (AddCircle.equivIoc p 0 x).property
  rwa [zero_add] at h

theorem project (x : AddCircle p) : (value x : AddCircle p) = x :=
  (AddCircle.equivIoc p 0).symm_apply_apply x

theorem law :
    MeasurePreserving (@value p _) volume (volume.restrict (Ioc 0 p)) := by
  have h := (measurePreserving_subtypeVal measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc p (a := 0))
  change MeasurePreserving (@value p _) volume (volume.restrict (Ioc 0 (0+p))) at h
  rwa [zero_add] at h

theorem measurable : Measurable (@value p _) := law.measurable

end Circle

abbrev Base := UnitAddCircle
noncomputable abbrev circle : Measure Base := volume
scoped instance circle_probability : IsProbabilityMeasure circle :=
  ⟨UnitAddCircle.measure_univ⟩

noncomputable def rotation : Base ≃ᵐ Base :=
  MeasurableEquiv.addRight (↑(Real.sqrt 2) : UnitAddCircle)

theorem rotation_ergodic : Ergodic rotation circle := by
  apply (AddCircle.ergodic_add_right (a := (↑(Real.sqrt 2) : UnitAddCircle))).mpr
  rw [← AddCircle.denseRange_zsmul_iff,AddCircle.denseRange_zsmul_coe_iff,div_one]
  exact irrational_sqrt_two

end Threshold.Strips

end QINilpotent.PaperI
