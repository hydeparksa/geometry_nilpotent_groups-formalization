module

public import QINilpotent.PaperI.PolynomialMoments.Differential

/-! Polynomial moment bounds for logarithmic products and transformed velocities. -/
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

include Q

theorem gauge_poly : PolynomialMap (fun x : M × M × M => Mark.gauge d x.1 x.2.1 x.2.2) := by
  have b := PolynomialMap.linear (LinearMap.fst ℝ M (M × M))
  have p := PolynomialMap.linear (LinearMap.snd ℝ M (M × M))
  have v := p.map (LinearMap.fst ℝ M M)
  have w := p.map (LinearMap.snd ℝ M M)
  exact poly_directions (change_poly Q) (b.pair ((PolynomialMap.const 0).pair b))
    ((PolynomialMap.const 0).pair (w.pair v)) (fun _ => change_derivative D.smooth _ _ _)

theorem PolyMoments.bch {x y : Ω → M} (hx : PolyMoments μ x) (hy : PolyMoments μ y) :
    PolyMoments μ (fun ω => d.product (x ω,y ω)) := (hx.pair hy).poly (Cocycle.product_poly Q)

theorem PolyMoments.gauged {b v x y : Values M (Hilbert μ)} (h : Gauged d b v x y)
    (hb : PolyMoments μ (rep b)) (hv : PolyMoments μ (rep v)) (hx : PolyMoments μ (rep x)) :
    PolyMoments μ (rep y) :=
  ((hb.pair (hv.pair hx)).poly (gauge_poly Q)).congr (EventuallyEq.symm h)

end QINilpotent.PaperI.Scaling
