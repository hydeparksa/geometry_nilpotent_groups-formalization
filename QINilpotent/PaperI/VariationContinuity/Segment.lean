module

public import QINilpotent.PaperI.VariationDescent.Equations

/-! The mean value estimate on a single segment needs only the given line derivative. We assume no prior joint continuity of the primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable [IsIsometricSMul G G]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : G → Z} {d : G → V →L[ℝ] Z}
    (der : ∀ v, alongDeriv H.horizontal F v (fun x => d x v))

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
include der in
theorem segment_bound {A : ℝ} (x : G) (v : V)
    (bd : ∀ t ∈ Icc (0:ℝ) 1, ‖d (x * H.horizontal.lift (t • v))‖ ≤ A) :
    dist (F x) (F (x * H.horizontal.lift v)) ≤ A * ‖v‖ := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => F (x * H.horizontal.lift (t • v)))
    (f' := fun t : ℝ => d (x * H.horizontal.lift (t • v)) v)
    (fun t _ => (der v x t).hasDerivWithinAt)
    (fun t ht => ((d _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (bd t ht) (norm_nonneg v)))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [dist_comm,dist_eq_norm_sub]
  simpa only [one_smul,zero_smul,Horizontal.lift,map_zero,e.zero,mul_one,sub_zero,norm_one] using h

omit [FiniteDimensional ℝ V] in
theorem polygon_dist {K : ℝ≥0} (b : ∀ v, dist 1 (H.horizontal.lift v) ≤ K * ‖v‖)
    {y : G} {r : ℝ} (h : Polygon e i y r) : dist 1 y ≤ K * r := by
  induction h with
  | start => simp
  | @step y r h v ih =>
    rw [mul_add]
    refine (dist_triangle _ y _).trans (add_le_add ih ?_)
    have g := b v
    rw [← dist_mul_left y 1,mul_one] at g
    exact g

end QINilpotent.PaperI.Geometry.Variation
