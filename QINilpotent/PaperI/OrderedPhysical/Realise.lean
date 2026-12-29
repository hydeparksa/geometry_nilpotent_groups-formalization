module

public import QINilpotent.PaperI.OrderedPhysical.Choose

/-! The comparison potential on a free list is the actual marked
cocycle potential. No spanning condition on its physical letters is
needed, even for the short auxiliary lists. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom

theorem realise {k : ℕ} (step : m ≤ k) (α : Type*) [Fintype α] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0)
      (F : Transport.Frame (Detection.tensor V p) ι)
      (b : Data C S F (fun l => Scalar.integral e S ((eta V.p θ).flip l)) k),
      (∀ x, b.lift x ∈ FirstMap.inner (avg θ) I) →
      (∀ x, V.p (avg θ (b.lift x)) = x) → b.Represents α := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill F b inner lift a
  have E := Loops.free_system Q C h mom (b.model α) (Data.basis α)
    (b.lift ∘ a) b.step step I V hn p kill (fun j => inner _)
  simp only [Function.comp_apply,lift] at E
  exact E

end Ordered

end QINilpotent.PaperI
