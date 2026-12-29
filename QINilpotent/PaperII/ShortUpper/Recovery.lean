module

public import QINilpotent.PaperII.ShortUpper.Moments
public import QINilpotent.PaperII.ShortAtoms.Recovery

/-! Upper coordinates separate the points of each projected fibre. Recovery therefore forces the graph parameter to vanish on the regular part, contradicting the choice of leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {σ : ℂ →L[ℝ] d.row 0} {x y : G}
namespace Projected

noncomputable def tag (k : ℕ × Fin (finrank ℝ M)) :=
  letter Q P.w k.1 (ofRealCLM.toLinearMap.comp ((finBasis ℝ M).coord k.2))

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem tag_upper (l : List (ℕ × Fin (finrank ℝ M))) : ∃ n, Upper Q P.w n (mon P.tag l) := by
  induction l with
  | nil => exact ⟨0,.one⟩
  | cons k _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨k.1+1+n,.cons k.1 (ofRealCLM.toLinearMap.comp ((finBasis ℝ M).coord k.2)) h⟩

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
  [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem tag_level (t : P.F x = P.F y) (a : Level P.tag (fun _ => True) x y) : x = y := by
  have v : P.w x = P.w y := by
    rw [← Q.sum_layers (P.w x),← Q.sum_layers (P.w y)]
    refine Finset.sum_congr rfl fun k _ => (finBasis ℝ M).repr.injective ?_
    ext l
    exact ofReal_injective (a (k,l) trivial)
  apply P.embedding.injective
  rw [w,w,t] at v
  exact mul_left_cancel (e'.exp.symm.injective v)

include P in
theorem impossible (A : PrincipalPlane d e i σ) : False := by
  have q := (P.rows A).stationary (c₀ := P.tag) (fun _ _ h t => P.tag_level h t)
    (fun l => by
      obtain ⟨n,t⟩ := P.tag_upper l
      exact ⟨_,P.all_moments A t le_rfl⟩)
  apply P.endleaf P.sheet.law P.sheet.nz
  filter_upwards [P.pull_ae q,P.signal_ae A] with x h t m
  exact ⟨m,P.parameters_zero A t (h m x rfl)⟩

end Projected

end QINilpotent.PaperII.Short
