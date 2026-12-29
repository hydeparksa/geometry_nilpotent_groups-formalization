module

public import QINilpotent.PaperI.MovingResult.Theorem

/-! No basing assumption is needed for quasi-isometries with the usual metric inequalities. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull

universe u w
variable {G H : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    {P : Split C} {Q : Split D} (Φ : Identification P Q)
    (u : Subdivision G) (v : Subdivision H) {A E : ℝ} {F : ℕ → G → H}

omit [IsIsometricSMul G G] [IsIsometricSMul H H] in
theorem PointwiseLimit.based {Φ : Identification P Q} {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (h : PointwiseLimit Φ R F) : PointwiseLimit Φ R (fun n g => (F n 1)⁻¹ * F n g) := by
  intro x
  have t := h 0
  simp only [map_zero,e.zero] at t
  have hn : Tendsto (fun n => logAt Q (R n) (F n 1)⁻¹) atTop (𝓝 0) := by
    simpa only [logAt_neg,neg_zero] using t.neg
  have l := logAt_mul_limit Q hr hn (h x)
  rwa [Q.prod_left] at l

include u v

theorem th_moving_metric {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (qi : ∀ n, QuasiIsometry A E (F n)) (lim : PointwiseLimit Φ R F)
    (FR : Estimates.Heat.Input.{0,w}) : LiftsModulo Φ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK⟩ := exists_nat_gt (A+E+A*E)
  exact th_moving Φ (u.compact 1) (unit_nhds G) (v.compact 1) (unit_nhds H) hr
    (fun n => (based_metric (qi n) (F n 1)⁻¹).words (by simp) u v hK) (lim.based hr) FR

end QINilpotent.PaperI.Moving
