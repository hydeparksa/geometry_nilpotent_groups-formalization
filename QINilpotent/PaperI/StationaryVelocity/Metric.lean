module

public import QINilpotent.PaperI.StationaryVelocity.Data

/-! Producing the stationary data from the metric bounds on the original family. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsIsometricSMul G G] [Group H] [MetricSpace H] [IsIsometricSMul H H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}

namespace Cocycle
variable {F : Cocycle μ G d} [IsProbabilityMeasure μ] [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (v : F.Velocity e θ) (r : F.Acts S) (strong : S.Strong)
variable (hS : Stationary S) (hj : F.Joint) (u : Subdivision G) (w : Subdivision H)
    {K R : ℝ} (hf : ∀ᵐ ω ∂μ, QuasiIsometry K R (F.map ω))

include C D v r strong hS hj u w hf

theorem Velocity.marked : F.Marked e S θ := by
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨dims,onto⟩ := v.ambient (C := C) (D := D) r strong hS hj u w hf
  exact ⟨v,r,strong,hS,F.bounds Q e hj,dims,by rw [derived_top D]; exact onto⟩

end Cocycle

end QINilpotent.PaperI.Scaling
