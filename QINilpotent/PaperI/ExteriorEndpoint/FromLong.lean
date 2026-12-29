module

public import QINilpotent.PaperI.ExteriorEndpoint.Cases

/-! Choosing the exterior length simultaneously for all the rows proves the precise windows on any ambient flow. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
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
    {n : ℕ}

include Q C h mom

theorem from_long :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
    Central I → (∀ a v, V.act (avg θ) a v ∈ T.first) →
    ∀ K : SecondMark e I (avg θ), LongRows C m V p A h.strong K →
    ∀ i, ∀ X : L, ∃ p q, ReturnWindow e S X 3 1 ((eta V.p θ) X (A.x i)) p q := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins hc image K long
  have good (x : L) : Well (fluct (θ x)) := fun l =>
    (PolyMoments.rows _).mp (mom x).fluctuation l
  have mc := h.mc D C
  have sig := row_signal C mc hn h.stationary good h.strong h.acts.spatial image A
  intro i X
  have res := endpoint (fun i => (eta V.p θ).flip (A.x i)) sig X
    (run_cases Q C h mom I V hn p kill A ins hc image K long X) i
  exact res.window

end Exterior

end QINilpotent.PaperI
