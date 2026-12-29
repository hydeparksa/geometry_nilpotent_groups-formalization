module

public import QINilpotent.PaperI.LiftGraph.Product
public import QINilpotent.PaperI.LiftGraph.Central

/-! The quadratic correction and its exact differential, before the orthogonal cancellation. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (A : L →ₗ[ℝ] H) {p : Values H (Hilbert μ)} {d v : L →ₗ[ℝ] Values H (Hilbert μ)}
    {t : Values H (Hilbert μ)} {a b : L} (strong : S.Strong) (hc : Central N)

noncomputable def corr (A : L →ₗ[ℝ] H) (p : Values H (Hilbert μ))
    (d v : L →ₗ[ℝ] Values H (Hilbert μ)) :=
  (pair (bracket H) p).comp v - (1/2 : ℝ) • (pair (bracket H) p).comp (cov A p d)

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem corr_apply (x : L) : corr A p d v x =
    pair (bracket H) p (v x) - (1/2 : ℝ) • pair (bracket H) p (cov A p d x) := rfl

include C strong hc

omit [IsProbabilityMeasure μ] in
theorem der_half (hp : Within N p) (hd : Derivative S e p d)
    (hcurv : A (e.ad a b) - ⁅A a,A b⁆ ∈ second N) :
    (1/2 : ℝ) • der A e a b ((pair (bracket H) p).comp (cov A p d)) =
      pair (bracket H) (cov A p d a) (cov A p d b) := by
  rw [hd.product A strong C.smooth (hd.square C A a b),hc.nested hp hcurv,
    skew (bracket H) bracket_skew (cov A p d b)]
  match_scalars
  ring

omit [IsProbabilityMeasure μ] in
theorem der_corr (hp : Within N p) (hd : Derivative S e p d)
    (hcurv : A (e.ad a b) - ⁅A a,A b⁆ ∈ second N) (hv : Equation S e A v a b t) :
    der A e a b (corr A p d v) =
      pair (bracket H) (cov A p d a) (v b) + pair (bracket H) (v a) (cov A p d b) -
      pair (bracket H) (cov A p d a) (cov A p d b) - pair (bracket H) p t := by
  rw [corr,map_sub,map_smul,der_half C A strong hc hp hd hcurv,hd.product A strong C.smooth hv,
    skew (bracket H) bracket_skew (cov A p d b)]
  abel

end QINilpotent.PaperI.Mark
