module

public import QINilpotent.PaperI.CoarseMetric.Metric

/-! The graded limit of a stationary family of quasi-isometries with common constants is an isomorphism. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [MetricSpace H] [IsIsometricSMul H H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [MetricSpace G] [IsIsometricSMul G G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} (u : Subdivision G) (v : Subdivision H)
    {K R : ℝ} (hf : ∀ᵐ ω ∂μ, QuasiIsometry K R (F.map ω))

include u v hf

omit [IsTopologicalGroup H] [IsTopologicalGroup G] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem word_bounds : ∃ k : ℕ, ∀ᵐ ω ∂μ,
    WordQI (unitBall G) (unitBall H) k (F.map ω) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (K + R + K*R)
  refine ⟨k,?_⟩
  filter_upwards [F.one,hf] with ω ho h
  exact h.words (by rw [map,ho,d.zero]) u v hk

theorem Limit.isomorphism {Φ : L → M} (s : F.Limit P Q Φ) :
    Function.Bijective Φ ∧ finrank ℝ L = finrank ℝ M := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨k,hk⟩ := word_bounds u v hf
  exact ⟨s.bijective (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) hk,
    s.dimension (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) hk⟩

end Cocycle

end QINilpotent.PaperI.Scaling
