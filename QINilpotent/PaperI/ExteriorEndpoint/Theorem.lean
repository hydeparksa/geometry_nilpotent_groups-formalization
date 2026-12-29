module

public import QINilpotent.PaperI.ExteriorEndpoint.FromLong
public import QINilpotent.PaperI.AreaLong.Theorem

/-! Paper I §16, th:third. Every ambient flow has the return windows at length three and height one for each regular row. -/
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
    {n : ℕ} (hc : OnCompacts μ B.b)

include Q C h mom hc

theorem third_windows :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
    (∃ f : Flag.Frame T (Fin (finrank ℝ U)),
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f w (b.D C) J) →
    Central I → (∀ a v, V.act (avg θ) a v ∈ T.first) →
    (∀ X ∈ FirstMap.over (avg θ) V T.first,
      ∀ Z ∈ derived e (FirstMap.inner (avg θ) I), e.ad X Z = 0) →
    (∀ y ∈ I, V.p y ∈ T.first → ∀ z ∈ Mark.second I, ⁅y,z⁆ = 0) →
    ∀ i, ∀ X : L, ∃ p q, ReturnWindow e S X 3 1 ((eta V.p θ) X (A.x i)) p q := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w J A ins pow central image commute ref
  obtain ⟨K⟩ := Loops.second_mark D C h I V hn
  refine from_long Q C h mom I V hn p kill A ins central image K ?_
  intro i Y Z a hy mark hz read ha
  exact thirdY Q C h mom hc I V hn p kill A ins pow commute K i Y Z a hy mark hz read ha
    (ref_comm V p A K ref hy mark hz)

end Exterior

end QINilpotent.PaperI
