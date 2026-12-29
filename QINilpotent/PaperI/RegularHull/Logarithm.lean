module

public import QINilpotent.PaperI.RegularHull.Data

/-! Common quasi-isometry constants give all compact and moment bounds for the original logarithms. -/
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
    (v : Subdivision H)

include v in
theorem log_compact {B : Set G} (hB : IsCompact B) :
    ∃ R : Set M, IsCompact R ∧ ∀ x ∈ B, ∀ ω, T.log x ω ∈ R := by
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,E,qi⟩ := T.metric
  obtain ⟨C,hC⟩ := hB.isBounded.subset_closedBall (1 : G)
  refine ⟨_,(v.compact (K*C+E)).image d.exp.symm.continuous,fun x hx ω =>
    ⟨T.map ω x, mem_closedBall.mpr ?_,rfl⟩⟩
  have h := (qi ω).upper x 1
  rw [T.based] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hC hx))
    (zero_le_one.trans (qi ω).factor)) _)

include v in
theorem log_moments (g : G) : PolyMoments μ (T.log g) := by
  obtain ⟨A,hA,h⟩ := T.log_compact v (isCompact_singleton (x := g))
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn (continuous_id' (X := M)).continuousOn
  exact PolyMoments.of_bound (T.log_ae g) B (ae_of_all _ fun ω => hB _ (h g rfl ω))

noncomputable def data : Cocycle μ G d where
  b := T.log
  shift := T.shift.act
  mp := T.shift.mp
  moments g := (T.log_moments v g).all
  rule g k := ae_of_all _ (T.log_rule g k)

theorem data_map (ω : Ω) : (T.data v).map ω = T.map ω := by
  funext g
  exact d.exp.apply_symm_apply _

theorem on_compacts : OnCompacts μ (T.data v).b := by
  apply OnCompacts.of_bounded
  intro B hB
  obtain ⟨A,hA,h⟩ := T.log_compact v hB
  exact ⟨A,hA,fun g hg => ae_of_all _ (h g hg)⟩

end RegularHull

end QINilpotent.PaperI.Hull
