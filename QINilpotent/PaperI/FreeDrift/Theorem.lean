module

public import QINilpotent.PaperI.FreeDrift.Scale
public import QINilpotent.PaperI.FreeDrift.Growth
public import QINilpotent.PaperI.FreeDrift.Determinant

/-! The drift substitution preserves Lebesgue measure in exponential
coordinates. In particular compact tests can be changed without a
Jacobian factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module PaperII
open scoped ContDiff

open MeasureTheory Measure

namespace Drift
variable {V ι T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype T] {c : ℕ} (D : Drift V ι T) (F : Model V c) (z : T → ℝ)
variable [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]

theorem measure_preserving : MeasurePreserving (D.linear F z) ν ν := by
  refine ⟨(D.linear F z).measurable,?_⟩
  have one : (D.linear F z).toLinearMap.det = 1 := D.det F z
  have h := ν.map_linearMap_addHaar_eq_smul_addHaar (one.trans_ne one_ne_zero)
  simpa only [one,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using! h

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : F.L → E) :
    ∫ x, g (D.linear F z x) ∂ν = ∫ y, g y ∂ν :=
  (D.measure_preserving F z ν).integral_comp
    (D.equiv F z).toHomeomorph.measurableEmbedding g

end Drift

end QINilpotent.PaperI.Geometry.Free
