module

public import QINilpotent.PaperI.Gauges.Log

/-! Products and inverses of gauges, with arbitrary fixed linear changes of coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {T : Spatial S} {M W : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {x y : Ω → M} {w : Ω → W}
variable [IsProbabilityMeasure μ]
namespace Gauge
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

omit [FiniteDimensional ℝ W] in
theorem linear (h : Gauge e T x) (A : M →ₗ[ℝ] W) : Gauge e T (fun ω => A (x ω)) :=
  h.map (.linear A)

theorem neg (h : Gauge e T x) : Gauge e T (fun ω => -x ω) :=
  h.map PolynomialMap.identity.neg

theorem add (h : Gauge e T x) (k : Gauge e T y) : Gauge e T (fun ω => x ω + y ω) :=
  (h.pair k).linear (LinearMap.fst ℝ M M + LinearMap.snd ℝ M M)

theorem sub (h : Gauge e T x) (k : Gauge e T y) : Gauge e T (fun ω => x ω - y ω) :=
  (h.pair k).linear (LinearMap.fst ℝ M M - LinearMap.snd ℝ M M)

include Q

theorem product (h : Gauge e T x) (k : Gauge e T y) :
    Gauge e T (fun ω => d.product (x ω,y ω)) := (h.pair k).map (Cocycle.product_poly Q)

theorem relative (h : Gauge e T x) (k : Gauge e T y) :
    Gauge e T (fun ω => d.relative (x ω) (y ω)) := (h.pair k).map (relative_poly Q)

end Gauge

end QINilpotent.PaperI.Scaling
