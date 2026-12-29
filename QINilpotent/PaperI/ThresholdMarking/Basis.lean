module

public import QINilpotent.PaperI.ThresholdMarking.Rate

/-! Reassembling a linear map on a basis turns pointwise estimates into operator norm estimates. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
variable {w : ℝ → ℝ} {D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]
    [NormedSpace ℝ D] [NormedSpace ℝ E] [FiniteDimensional ℝ D]

noncomputable def column (D E : Type*) [NormedAddCommGroup D] [NormedAddCommGroup E]
    [NormedSpace ℝ D] [NormedSpace ℝ E] [FiniteDimensional ℝ D]
    (i : Fin (finrank ℝ D)) : E →L[ℝ] (D →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ D E ((finBasis ℝ D).coord i).toContinuousLinearMap

noncomputable def assemble (p : D → E) : D →L[ℝ] E :=
  ∑ i, column D E i (p (finBasis ℝ D i))

theorem assemble_linear (p : D →ₗ[ℝ] E) : assemble p = p.toContinuousLinearMap := by
  ext x
  change ContinuousLinearMap.apply ℝ E x (assemble p) = p x
  rw [assemble,_root_.map_sum]
  simp only [ContinuousLinearMap.apply_apply,column,ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply,← map_smul,← _root_.map_sum]
  exact congrArg p ((finBasis ℝ D).sum_repr x)

variable {f : ℕ → D →ₗ[ℝ] E}

theorem convergence {p : D → E} (h : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (p x))) :
    Tendsto (fun j => (f j).toContinuousLinearMap) atTop (𝓝 (assemble p)) := by
  simp_rw [← assemble_linear,assemble]
  exact tendsto_finsetSum _ (fun i _ =>
    (column D E i).continuous.continuousAt.tendsto.comp (h _))

theorem Rate.linear (h : ∀ x, Rate w (fun j => f j x)) :
    Rate w (fun j => (f j).toContinuousLinearMap) := by
  simp_rw [← assemble_linear,assemble]
  exact Rate.sum fun i => (h _).map (column D E i)

end Threshold

end QINilpotent.PaperI
