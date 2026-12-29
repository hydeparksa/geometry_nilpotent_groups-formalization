module

public import QINilpotent.PaperII.Carnot.Generation
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! Properness of bilipschitz embeddings with locally compact source.
The metric on the source induces the left uniformity. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open NNReal Filter Topology Metric Set

variable {G N : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [MetricSpace N]

theorem complete : CompleteSpace G := by
  have eq (x y : G) : dist (x⁻¹ * y) 1 = dist x y := by
    rw [← dist_mul_left x,mul_inv_cancel_left,mul_one,dist_comm]
  have : IsLeftUniformGroup G := by
    refine { uniformity_eq := ?_ }
    ext s
    rw [mem_uniformity_dist,Filter.mem_comap]
    constructor
    · rintro ⟨r,p,h⟩
      refine ⟨ball 1 r,ball_mem_nhds _ p,fun z hz => ?_⟩
      exact h (by rwa [mem_preimage,mem_ball,eq] at hz)
    · rintro ⟨U,n,m⟩
      obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp n
      refine ⟨r,p,fun x y d => m (h (mem_ball.mpr ?_))⟩
      exact (eq x y).trans_lt d
  exact IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G

theorem closed {f : G → N} {k l : ℝ≥0} (b : LipschitzWith k f) (a : AntilipschitzWith l f) :
    IsClosedEmbedding f := by
  have : CompleteSpace G := complete
  exact a.isClosedEmbedding b.uniformContinuous

end QINilpotent.PaperII.Flow
