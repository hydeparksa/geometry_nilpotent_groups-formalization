module

public import QINilpotent.PaperI.LiftGraph.Correction

/-! The whole non-central part of the differential is exactly the cut curvature. -/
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

include C strong hc in
omit [IsProbabilityMeasure μ] in
theorem der_cut (M : Space S) (hp : Within N p) (hd : Derivative S e p d)
    (hcurv : A (e.ad a b) - ⁅A a,A b⁆ ∈ second N) (hv : Equation S e A v a b t)
    (on_cut : ∀ x, cut M (cov A p d x) = cov A p d x)
    (in_J : ∀ x, Within (second N) (cut M (v x) - cov A p d x)) :
    der A e a b (corr A p d v) =
      pair (bracket H) (cut M (v a)) (cut M (v b)) - pair (bracket H) p t := by
  have hh := hc.pair_zero (in_J a) (in_J b)
  rw [map_sub (pair _),LinearMap.sub_apply,map_sub,map_sub,cut_remove _ (on_cut a),
    ← cut_transfer _ M (v a) (cov A p d b),on_cut] at hh
  rw [der_corr C A strong hc hp hd hcurv hv]
  rw [show pair (bracket H) (cut M (v a)) (cut M (v b)) = _ from
    sub_eq_iff_eq_add.mp (sub_eq_zero.mp hh)]
  abel

end QINilpotent.PaperI.Mark
