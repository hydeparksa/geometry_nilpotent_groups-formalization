module

public import QINilpotent.PaperI.VariationLaw.Third

/-! Assign weight one to horizontal increments and weight two to second readings. The two defects then have weights two and three. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : Triple V Z)

theorem scale₂ (ε d : ℝ) (v p q : V) :
    defect₂ R ε (d • v) (d • p) (d • q) = d^2 • defect₂ R ε v p q := by
  simp only [defect₂,map_smul,smul_apply]
  module

theorem scale₃ (ε d : ℝ) (v p q : V) (w y : V →L[ℝ] Z) :
    defect₃ R ε (d • v) (d • p) (d • q) (d^2 • w) (d^2 • y) =
      d^3 • defect₃ R ε v p q w y := by
  simp only [defect₃,map_sub,map_smul,smul_apply,sub_apply]
  module

theorem factor_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K) (h : ‖x‖ ≤ K*d) :
    ∃ y ∈ closedBall (0:E) K, x = d • y := by
  rcases hd.eq_or_lt with e|hd
  · rw [← e,mul_zero] at h
    exact ⟨0,mem_closedBall_self hk,by rw [norm_le_zero_iff.mp h,smul_zero]⟩
  refine ⟨d⁻¹ • x,?_,(smul_inv_smul₀ hd.ne' x).symm⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hd,mul_comm]
  exact h

end QINilpotent.PaperI.Geometry.Variation
