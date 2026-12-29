module

public import QINilpotent.PaperI.MovingSource.Scalar

/-! The first block is a continuous function of the component law. It is the average of a continuous logarithmic derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

variable {P Q} (Φ : Identification P Q)

variable {B : Set G} {E : Set H} (T : Family e d B E)
    {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] (π : Ω ≃ₜ T.carrier)

variable [MeasurableSpace Ω] [BorelSpace Ω] (μ : ProbabilityMeasure Ω)

noncomputable def jetMean : L →L[ℝ] M :=
  ∫ ω, T.jet π ω ∂(μ : Measure Ω)

noncomputable def block : Module.End ℝ (letters Q) :=
  (projection Q).comp ((jetMean T π μ).toLinearMap.comp (letter Φ))

omit [T2Space Ω] [SecondCountableTopology Ω] in
theorem block_cont (v : letters Q) :
    Continuous (fun μ => block Φ T π μ v) := by
  have t : Continuous (jetMean T π) :=
    ProbabilityMeasure.continuous_integral_of_compactSpace
      (⟨T.jet π,T.jet_cont π⟩ : C(Ω,L →L[ℝ] M))
  exact (projection Q).continuous_of_finiteDimensional.comp
    (t.clm_apply (continuous_const (y := letter Φ v)))

omit [T2Space Ω] [SecondCountableTopology Ω] in
theorem jetMean_eq {θ : L →ₗ[ℝ] Values M (Hilbert (μ : Measure Ω))}
    (real : ∀ a, (fun ω => T.jet π ω a) =ᵐ[(μ : Measure Ω)] rep (θ a)) :
    (jetMean T π μ).toLinearMap = (Mark.mean _).comp θ := by
  ext1 a
  change (∫ ω, T.jet π ω ∂(μ : Measure Ω)) a = Mark.mean _ (θ a)
  rw [ContinuousLinearMap.integral_apply
    ((T.jet_cont π).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_congr_ae (real a)]
  apply (evalEquiv ℝ M).injective
  apply LinearMap.ext
  intro l
  exact ((rep_real (θ a)).row_mean l).trans (mean_apply _ _).symm

end QINilpotent.PaperI.Moving
