module

public import QINilpotent.PaperII.AuditMetric.Upper
public import QINilpotent.PaperII.AuditMetric.Lower

/-! The intrinsic horizontal distance is comparable with every compatible homogeneous left invariant distance. In particular it gives the same Lipschitz maps. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]

include H

theorem comparison : ∃ C : ℝ, 0 < C ∧ ∀ x y, dist x y ≤ C * horizontalDist e i x y ∧
    horizontalDist e i x y ≤ C * dist x y := by
  obtain ⟨A,a,l⟩ := lower H
  obtain ⟨B,b,r⟩ := upper H
  refine ⟨max A B,by positivity,fun x y => ?_⟩
  obtain ⟨t,h,j⟩ := r x y
  constructor
  · rw [← div_le_iff₀' (show 0 < max A B by positivity)]
    apply le_csInf ⟨t,h⟩
    intro s hs
    rw [div_le_iff₀' (show 0 < max A B by positivity)]
    exact (l _ _ _ hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (costs_nonneg hs))
  exact (csInf_le ⟨0,fun _ k => costs_nonneg k⟩ h).trans
    (j.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

theorem lip_iff (F : G → G) : intrinsicLip e i F ↔ ∃ K : ℝ≥0, LipschitzWith K F := by
  obtain ⟨C,c,d⟩ := comparison H
  constructor
  · rintro ⟨K,k,b⟩
    refine ⟨⟨C*(K*C),by positivity⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x) (F y) ≤ C*(K*C) * dist x y
    rw [mul_assoc,mul_assoc]
    exact (d _ _).1.trans (mul_le_mul_of_nonneg_left
      ((b x y).trans (mul_le_mul_of_nonneg_left (d _ _).2 k.le)) c.le)
  rintro ⟨K,h⟩
  refine ⟨C*((K+1)*C),by positivity,fun x y => ?_⟩
  rw [mul_assoc,mul_assoc]
  have z : dist (F x) (F y) ≤ ((K:ℝ)+1) * dist x y := (h.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le dist_nonneg)
  exact (d _ _).2.trans (mul_le_mul_of_nonneg_left
    (z.trans (mul_le_mul_of_nonneg_left (d _ _).1 (by positivity))) c.le)

end QINilpotent.PaperII.Audit
