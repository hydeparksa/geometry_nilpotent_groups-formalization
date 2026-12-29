module

public import QINilpotent.PaperI.BoxDiagonal.Iso

/-! Every matching side is itself an admissible ordinary scale. -/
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
variable [Fintype ι]
namespace Record
variable (z : Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V]

omit [Fintype ι] in
theorem side_le_upper : z.r * z.t^(1/2:ℝ) ≤ z.R^2 := by
  apply le_trans _ z.range.upper
  change z.r * z.t^(1/2:ℝ) ≤ z.r * z.t^4
  apply mul_le_mul_of_nonneg_left _ z.range.rpos.le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le z.range.aspect (by norm_num)

theorem side_range {s : ℚ} (hs : s ∈ levels f) :
    M.range z.R z.ω z.b (side z.r z.t s) := by
  have a : (1:ℝ)/2 ≤ s := by simpa using (Rat.cast_le (K := ℝ)).mpr (level_bounds f hs).1
  have b : (s:ℝ) ≤ 1 := by exact_mod_cast (level_bounds f hs).2
  refine ⟨z.good,z.range.lo.trans ?_,le_trans ?_ z.side_le_upper,z.range.centre dist_nonneg⟩
  · exact le_mul_of_one_le_right z.range.rpos.le (Real.one_le_rpow z.range.aspect (by linarith))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le z.range.aspect (by linarith)) z.range.rpos.le

end Record

end QINilpotent.PaperI.Geometry
