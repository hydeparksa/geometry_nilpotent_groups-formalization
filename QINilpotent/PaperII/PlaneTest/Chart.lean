module

public import QINilpotent.PaperII.PlaneTest.Weights

/-! The hypotheses on a parametrised orbit and its retained projection. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}

structure Chart (J : Subgroup (V ≃ₗ[ℝ] V)) (R B : Submodule ℝ V)
    (P : V →L[ℝ] V) (F : U → V →L[ℝ] V) : Prop where
  continuous : Continuous F
  generic : ∀ S ∈ orbit J R, ∀ᶠ A in GenericFrame.generic J, ∃ u, push A S = push (F u) R
  rank : ∀ u, finrank ℝ (push P (push (F u) R)) = finrank ℝ B
  identify : ∀ u v, push P (push (F u) R) ≤ push P (push (F v) R) → u = v
  retains : B.orthogonalProjectionOnto.comp P = B.orthogonalProjectionOnto

theorem faithful (e : R.starProjection = S.starProjection) : R = S := by
  ext x
  rw [← Submodule.starProjection_eq_self_iff,← Submodule.starProjection_eq_self_iff,e]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem range_push (A : V →L[ℝ] V) (L : E →L[ℝ] V) :
    (A.comp L).toLinearMap.range = push A L.toLinearMap.range :=
  LinearMap.range_comp _ _

omit [FiniteDimensional ℝ V] in
theorem push_subtype (A : V →L[ℝ] V) (R : Submodule ℝ V) :
    (A.comp R.subtypeL).toLinearMap.range = push A R := by
  rw [range_push]
  change push A R.subtype.range = _
  rw [Submodule.range_subtype]

variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [MeasurableSpace U] [BorelSpace U]

omit [NormedSpace ℝ U] [FiniteDimensional ℝ U] in
theorem measurable_push (c : Continuous F) (R : Submodule ℝ V) :
    Measurable (fun u => (push (F u) R).starProjection) := by
  simp_rw [← push_subtype]
  exact measurable_projector.comp (c.clm_comp (continuous_const (y := R.subtypeL))).measurable

namespace Chart
variable (h : Chart J R B P F)
include h

theorem full : MeasurableEmbedding (fun u => (push (F u) R).starProjection) :=
  (measurable_push h.continuous R).measurableEmbedding fun u v e =>
    h.identify u v (by rw [faithful e])

theorem projected : MeasurableEmbedding (fun u => (push P (push (F u) R)).starProjection) := by
  have t : Measurable (fun u => (push P (push (F u) R)).starProjection) := by
    simp_rw [← push_mul]
    exact measurable_push (continuous_const.mul h.continuous) R
  exact t.measurableEmbedding (fun u v e => h.identify u v (faithful e).le)

end Chart

end QINilpotent.PaperII.PlaneTest
