module

public import QINilpotent.PaperI.VelocityMC.Graph

/-! Move derivatives of the scalar logarithm onto the smooth test vector. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] (law : smoothLaw e)
variable {u : Hilbert μ} (hu : S.Smooth e u)

include law hu r

omit [FiniteDimensional ℝ L] in
theorem Velocity.test (l : Dual ℝ M) (b : L) (g : G) :
    ⟪F.row l g,S.D e (e.Ad g b) u⟫ + ⟪θ b l,S.T g⁻¹ u⟫ -
      ⟪θ (e.Ad g b) l,u⟫ + ⟪v.remainder Q l b g,u⟫ = 0 := by
  have hh := (v.graph Q r l b g).skew (hu.hasD law _)
  rw [inner_add_left,inner_sub_left] at hh
  rw [S.adj,inv_inv]
  linarith

end Cocycle

end QINilpotent.PaperI.Scaling
