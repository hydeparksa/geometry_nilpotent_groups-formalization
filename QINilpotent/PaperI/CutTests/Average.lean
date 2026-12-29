module

public import QINilpotent.PaperI.CutTests.Smooth

/-! Convolution of an orbit with a real test function. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable [CompleteSpace E] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hS : S.Strong) (φ : Test e univ) (x : E)

noncomputable def avg (S : Action G E) := ∫ g, φ.val g • S.T g x ∂μ

include hS

omit [CompleteSpace E] [IsTopologicalGroup G] in
theorem avg_integrable : Integrable (fun g => φ.val g • S.T g x) μ :=
  ((test_cont φ).smul (hS x)).integrable_of_hasCompactSupport
    ((test_compact φ).smul_right (f' := fun g => S.T g x))

theorem avg_translate (g : G) : S.T g (avg μ φ x S) =
    ∫ y, φ.val (g⁻¹*y) • S.T y x ∂μ := by
  rw [avg,← ContinuousLinearMap.integral_comp_comm _ (avg_integrable μ hS φ x),
    ← integral_mul_left_eq_self (fun y => φ.val (g⁻¹*y) • S.T y x) g]
  simp only [map_smul, inv_mul_cancel_left, S.mul]

omit [IsTopologicalGroup G] in
theorem avg_inner (z : E) : ⟪z,avg μ φ x S⟫ =
    ∫ y, φ.val y * ⟪z,S.T y x⟫ ∂μ := by
  have hh := (innerSL ℝ z).integral_comp_comm (avg_integrable μ hS φ x)
  change (∫ y, ⟪z,φ.val y • S.T y x⟫ ∂μ) = ⟪z,avg μ φ x S⟫ at hh
  simpa only [real_inner_smul_right] using hh.symm

end Action

end QINilpotent.PaperI.Cuts
