module

public import QINilpotent.PaperI.GradedNorm.Size

/-! Gauge balls are compact and form a neighbourhood basis at zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {B : Set G} {r : ℝ}

open Metric

theorem gauge_compact (r : ℝ) : IsCompact {x | gauge P x ≤ r} := by
  let _ := (graded P).metric
  have : LocallyCompactSpace P.Point := P.chart.exp.symm.isClosedEmbedding.locallyCompactSpace
  have he : {x | gauge P x ≤ r} = P.chart.exp.symm '' closedBall 1 r := by
    ext x
    rw [mem_ofPred_eq,gauge_dist P,dist_comm]
    exact ⟨fun h => ⟨P.chart.exp x,mem_closedBall.mpr h,P.chart.exp.symm_apply_apply _⟩,
      by rintro ⟨y,hy,rfl⟩; rw [P.chart.exp.apply_symm_apply]; exact mem_closedBall.mp hy⟩
  rw [he]
  exact (compact_ball_one (graded P).dilations r).image P.chart.exp.symm.continuous

theorem gauge_nhds {A : Set L} (h : A ∈ 𝓝 0) : ∃ r > 0, ∀ x, gauge P x < r → x ∈ A := by
  let _ := (graded P).metric
  have ha : P.chart.exp.symm ⁻¹' A ∈ 𝓝 1 := by
    rw [← P.chart.zero]
    exact P.chart.exp.symm.continuous.continuousAt.preimage_mem_nhds
      (by rwa [P.chart.exp.symm_apply_apply])
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨r,hr,fun x hx => ?_⟩
  rw [gauge_dist P,dist_comm] at hx
  have hh' := hh (mem_ball.mpr hx)
  rwa [mem_preimage,P.chart.exp.symm_apply_apply] at hh'

theorem between_zero {x y : L} (he : between P x y = 0) : x = y := by
  let _ := (graded P).metric
  rw [between_dist P] at he
  exact P.chart.exp.injective (dist_eq_zero.mp he)

end QINilpotent.PaperI.Geometry
