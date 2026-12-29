module

public import QINilpotent.PaperI.CoarseMetric.Riemannian

/-! In a locally compact group with a left-invariant length metric, all closed balls are compact. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]

theorem Subdivision.compact [IsTopologicalGroup G] [LocallyCompactSpace G]
    (h : Subdivision G) (R : ℝ) : IsCompact (closedBall (1 : G) R) := by
  obtain ⟨r,hr,hc⟩ := Metric.exists_isCompact_closedBall (1 : G)
  obtain ⟨n,hn⟩ := exists_nat_gt (R/r)
  have hh (k : ℕ) : IsCompact ((closedBall (1 : G) r)^k) := by
    induction k with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ k ih => rw [pow_succ]; exact ih.mul hc
  apply (hh n).of_isClosed_subset isClosed_closedBall
  intro g hg
  have he : dist 1 g < (n : ℝ)*r :=
    (dist_comm _ _).trans_le (mem_closedBall.mp hg) |>.trans_lt ((div_lt_iff₀ hr).mp hn)
  simpa only [inv_one,one_mul] using h.word 1 g hr n he

abbrev unitBall (G : Type*) [Group G] [MetricSpace G] := closedBall (1:G) 1

omit [IsIsometricSMul G G] in
theorem unit_nhds (G : Type*) [Group G] [MetricSpace G] : unitBall G ∈ 𝓝 (1:G) :=
  closedBall_mem_nhds _ one_pos

theorem unit_dist {x y : G} {n : ℕ} (h : x⁻¹*y ∈ (unitBall G)^n) : dist x y ≤ n := by
  simpa only [mul_one] using word_dist h

theorem Subdivision.unit (h : Subdivision G) {x y : G} {n : ℕ} (a : dist x y < n) :
    x⁻¹*y ∈ (unitBall G)^n := h.word x y one_pos n (by rwa [mul_one])

end QINilpotent.PaperI.Scaling
