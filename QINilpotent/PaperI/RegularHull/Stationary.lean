module

public import QINilpotent.PaperI.RegularHull.Field

/-! Ergodicity and the given metric inequalities supply the stationary hypotheses, including dimensions and surjectivity. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
namespace RegularHull
variable (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    (v : Subdivision H) {m : ℕ} (D : CentralFiltration d m)
variable [FiniteDimensional ℝ L]
variable [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) (u : Subdivision G)

omit [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    [IsIsometricSMul G G] in
theorem strong : T.shift.koopman.Strong := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  let _ := e.exp.symm.secondCountableTopology
  exact T.shift.strong

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
include u in
theorem words :
    ∃ J, ∀ ω, WordQI (unitBall G) (unitBall H) J (originalMap (T.data v) ω) := by
  obtain ⟨K,R,qi⟩ := T.metric
  obtain ⟨J,hJ⟩ := exists_nat_gt (K + R + K*R)
  refine ⟨J,fun ω => ?_⟩
  change WordQI _ _ J ((T.data v).map ω)
  rw [T.data_map]
  exact (qi ω).words (T.based ω) u v hJ

include D C u in
theorem marked :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ),
      (∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a)) ∧
      (T.data v).Marked e T.shift.koopman θ ∧ ∀ a, PolyMoments μ (rep (θ a)) := by
  obtain ⟨θ,eq,vel,mom⟩ := T.velocity v D
  obtain ⟨K,R,qi⟩ := T.metric
  refine ⟨θ,eq,vel.marked D C T.shift.apply T.strong T.shift.stationary T.log_joint
    u v (K := K) (R := R) (ae_of_all _ fun ω => ?_),mom⟩
  rw [T.data_map]
  exact qi ω

end RegularHull

end QINilpotent.PaperI.Hull
