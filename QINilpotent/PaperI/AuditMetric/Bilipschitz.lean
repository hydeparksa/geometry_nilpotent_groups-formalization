module

public import QINilpotent.PaperI.AuditMetric.Riemannian

/-! Every polygonal bilipschitz bound in the examples transfers uniformly to a left invariant Riemannian metric on any exponential realisation of the same topological group. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise

open Bundle Manifold
open scoped NNReal Manifold

variable {G L : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L)
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (I : ModelWithCorners ℝ E X) [ChartedSpace X G]
    [RiemannianBundle (fun x : G => TangentSpace I x)] [IsRiemannianManifold I G]

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [LieGroup I ∞ G]
    [IsContinuousRiemannianBundle E (fun x : G => TangentSpace I x)]
    (A : Exponential I G M)

omit [IsIsometricSMul G G] [RiemannianBundle (fun x : G => TangentSpace I x)]
    [IsRiemannianManifold I G] [IsContinuousRiemannianBundle E (fun x : G => TangentSpace I x)] in
include A in
theorem smooth_exp : ContMDiff 𝓘(ℝ,L) I ∞ e.exp := by
  let f := e.logHom A.chart (MonoidHom.id G) continuous_id
  exact (A.exp.contMDiff.comp f.contDiff.contMDiff).congr fun v =>
    (e.exp_logHom A.chart (MonoidHom.id G) continuous_id v).symm

include A in
theorem compare_riemannian : ∃ B, Comparison e B := by
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  exact comparison e I ((smooth_exp e I A).of_le (by simp) _)

omit [IsIsometricSMul G G] in
theorem Comparison.bi {B K : ℝ} (h : Comparison e B) {f : G → G} (p : Bi e f K) :
    LipschitzWith (B*K*B).toNNReal f ∧ AntilipschitzWith (B*K*B).toNNReal f := by
  have hb := zero_le_one.trans h.unit
  have hk := zero_le_one.trans p.unit
  have bound (x y u v : G) (a : length e (x⁻¹*y) ≤ K * length e (u⁻¹*v)) :
      dist x y ≤ ((B*K*B).toNNReal:ℝ) * dist u v := by
    refine (h.upper _ _).trans ?_
    rw [Real.coe_toNNReal _ (by positivity),mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (h.lower _ _) hk)) hb
  exact ⟨LipschitzWith.of_dist_le_mul fun x y => bound _ _ _ _ (p.upper x y),
    AntilipschitzWith.of_le_mul_dist fun x y => bound _ _ _ _ (p.lower x y)⟩

end QINilpotent.PaperI.Examples.Paths
