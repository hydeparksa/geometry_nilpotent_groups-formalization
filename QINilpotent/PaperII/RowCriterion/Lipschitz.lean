module

public import QINilpotent.PaperII.Flow.Projection
public import QINilpotent.PaperII.Shared.CoordinateBounds

/-! The horizontal lifting identity for a graded homomorphism
implies commutation with dilations and hence a global Lipschitz bound. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem scale (H : Stratified e D i c) (K : Stratified d D' j c')
    (h : Flow.Graded e i d j π A) (r : ℝ) (p : 0 < r) (n : N) :
    π (D'.δ r n) = D.δ r (π n) := by
  let f (z : N) := π (D'.δ r z) * (D.δ r (π z))⁻¹
  have inv (w : E) (x : N) : f (x * K.horizontal.lift w) = f x := by
    change f (x * d.exp (j w)) = _
    simp only [f,map_mul,K.scale p,h.lift,H.scale p,A.map_smul,mul_inv_rev]
    group
  exact mul_inv_eq_one.mp ((K.generates.constant inv n).trans (by simp [f]))

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem lip [LocallyCompactSpace N] [IsIsometricSMul G G] [IsIsometricSMul N N]
    (H : Stratified e D i c) (K : Stratified d D' j c') (h : Flow.Graded e i d j π A) :
    ∃ k, LipschitzWith k π := by
  have a (r : ℝ) (hr : 0 < r) (n : N) :
      dist (π (D'.δ r n)) 1 = (r ^ 1) • dist (π n) 1 := by
    simpa only [map_one,pow_one,smul_eq_mul,scale H K h r hr] using D.scale hr (π n) 1
  obtain ⟨k,b⟩ := homogeneous_bound (D := D') (h.cont.dist continuous_const)
    (by simp) a
  refine ⟨k,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have t := b (y⁻¹ * x)
  rw [map_mul,map_inv,Real.norm_of_nonneg dist_nonneg,pow_one,← dist_mul_left (π y),
    mul_inv_cancel_left,mul_one,← dist_mul_left y,mul_inv_cancel_left,mul_one] at t
  exact t

end QINilpotent.PaperII.RowCriterion
