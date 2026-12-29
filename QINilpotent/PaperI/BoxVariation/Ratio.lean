module

public import QINilpotent.PaperI.BoxVariation.OffDiagonal

/-! A gain of at least the threshold exponent survives division by the record error. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V]

theorem ratio_small {r s : ℚ} (hs : σ ≤ (s:ℝ) - (r:ℝ)) :
    Tendsto (fun n => (z n).ε⁻¹ * (z n).t^((r:ℝ)-(s:ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
    (tendsto_inv_atTop_zero.comp (relative_large z))
  · have := (z n).epos
    have := (z n).tpos
    positivity
  · change _ ≤ ((z n).t^σ * (z n).ε)⁻¹
    rw [mul_inv_rev,← Real.rpow_neg (z n).tpos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (z n).t from (z n).range.aspect) (by linarith)) (inv_nonneg.mpr (z n).epos.le)

end Record

end QINilpotent.PaperI.Geometry
