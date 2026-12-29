module

public import QINilpotent.PaperI.ScaleSmall.Closed

/-! The integral of a translated velocity lies in the same moment ball as the velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
variable [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {α : L →ₗ[ℝ] Hilbert μ} (T : Spatial S) (strong : S.Strong) (ha : ∀ a, All (α a))

omit [IsProbabilityMeasure μ] in
theorem average_bound {p : ENNReal} (hp : 1 ≤ p) {M : ℝ} {w : ℝ → Hilbert μ}
    (hc : Continuous w) (h : ∀ t, w t ∈ Level μ p M) :
    (∫ t in (0:ℝ)..1, w t) ∈ Level μ p M := by
  have hh := (level_convex hp).set_average_mem level_closed
    (μ := volume) (t := Ioc (0 : ℝ) 1) (by simp) (by simp)
    (Eventually.of_forall h) ((hc.intervalIntegrable _ _).1)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa [setAverage_eq,Measure.real] using hh

include T strong ha
omit [IsTopologicalGroup G]

omit [IsProbabilityMeasure μ] in
theorem integral_level (g : G) {p : ENNReal} (hp : 1 ≤ p) (ht : p ≠ ⊤) :
    Scalar.integral e S α g ∈ Level μ p (size p (α (e.exp.symm g))) := by
  refine average_bound hp (Scalar.segment_cont strong _) fun t => ?_
  unfold Scalar.segment
  rw [← T.size_eq (e.exp (t • e.exp.symm g))]
  exact mem_level (T.all _ (ha _) _ ht)

theorem integral_all (g : G) : All (Scalar.integral e S α g) := by
  intro p ht
  rcases le_total 1 p with hp | hp
  · exact level_finite (integral_level T strong ha g hp ht)
  · exact (Lp.memLp _).mono_exponent (hp.trans (by norm_num))

omit [IsProbabilityMeasure μ] in
theorem integral_bound (g : G) {p : ENNReal} (hp : 1 ≤ p) (ht : p ≠ ⊤) :
    size p (Scalar.integral e S α g) ≤ size p (α (e.exp.symm g)) :=
  level_le (integral_level T strong ha g hp ht) (positive _ _)

end QINilpotent.PaperI.Scaling
