module

public import QINilpotent.PaperI.MovingFlow.Image

/-! Paper I, §18, eq:movinglog. Expectations preserve the image of the space of lifting derivations. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ] [Fintype ι]
    {J U : Module.End ℝ V} (proj : Projects f J) (tri : Triangular f U)

variable (mom : OrderMoments f σ A)
    (det : Raises f (changeBy J U 1)) (rand : ∀ᵐ k ∂σ, Raises f (changeBy J U (A k)))


open Newton

include c proj tri mom det rand

theorem OrderMoments.lift_expected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : E →L[ℝ] E →L[ℝ] E) (p : E →ₗ[ℝ] V)
    (lift : ∀ᵐ k ∂σ, liftable β p (changeBy J U (A k))) :
    liftable β p (changeBy J U 1) := by
  apply (log_lifts β p det.nil).mpr
  apply mom.polynomial_mem c proj tri det rand coefficients (Fintype.card ι + 1)
  exact (lift.and rand).mono fun _ h => (log_lifts β p h.2.nil).mp h.1

end QINilpotent.PaperI.Moving
