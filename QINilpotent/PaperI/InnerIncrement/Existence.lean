module

public import QINilpotent.PaperI.InnerIncrement.Identify

/-! Obtain the transport directly from the Maurer–Cartan equation and the two exponential charts. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart K H} {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {c d : ℕ} (C : CentralFiltration e c) (D : CentralFiltration l d)
    [FiniteDimensional ℝ L] (hS : Stationary S)

theorem transport :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent H H := nilpotence D
    ∀ (I : LieIdeal ℝ H) (V : Piece I (second I) U) (h : MC e S ψ) (hn : Attains I ψ),
      Nonempty (Parallel e (h.rho hS C.smooth hn V).rows) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent H H := nilpotence D
  intro _ _ _ I V h hn
  exact parallel_exists C D (avg ψ) (h.rho hS C.smooth hn V)
    I V (h.in_second hS C.smooth hn) rfl

end QINilpotent.PaperI.Mark
