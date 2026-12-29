module

public import QINilpotent.PaperI.AuditMetric.Upper
public import QINilpotent.PaperI.CoarseMetric.Riemannian
public import QINilpotent.PaperI.AuditModel.Exponential

/-! Comparison with an arbitrary left invariant Riemannian distance. Continuity of the metric tensor is enough for the local upper bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise

open Bundle Manifold
open scoped ENNReal NNReal Manifold

variable {G L : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L)
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (I : ModelWithCorners ℝ E X) [ChartedSpace X G]
    [RiemannianBundle (fun x : G => TangentSpace I x)] [IsRiemannianManifold I G]

structure Comparison (B : ℝ) : Prop where
  unit : 1 ≤ B
  lower : ∀ x y, length e (x⁻¹*y) ≤ B * dist x y
  upper : ∀ x y, dist x y ≤ B * length e (x⁻¹*y)

variable [IsManifold I 1 G] [IsContinuousRiemannianBundle E (fun x : G => TangentSpace I x)]

omit [IsIsometricSMul G G] in
theorem local_riemannian (h : ContMDiffAt 𝓘(ℝ,L) I 1 e.exp 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in 𝓝 0, dist 1 (e.exp v) ≤ B * ‖v‖ := by
  obtain ⟨B,hB,k⟩ := eventually_riemannianEDist_le_edist_extChartAt I (1:G)
  have hc := (contMDiffAt_iff_target.mp h).2.contDiffAt
  rw [e.zero] at hc
  obtain ⟨K,s,hs,hK⟩ := hc.exists_lipschitzOnWith
  refine ⟨B*K+1,by positivity,?_⟩
  have t := e.exp.continuous.tendsto (0:L)
  rw [e.zero] at t
  filter_upwards [t.eventually k,hs] with v hv hvs
  rw [← IsRiemannianManifold.out (I := I)] at hv
  have h₁ := ENNReal.toReal_mono (by finiteness) hv
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist] at h₁
  have h₂ := hK.dist_le_mul 0 (mem_of_mem_nhds hs) v hvs
  rw [Function.comp_apply,Function.comp_apply,e.zero,dist_zero_left] at h₂
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem comparison (h : ContMDiffAt 𝓘(ℝ,L) I 1 e.exp 0) :
    ∃ B, Comparison e B := by
  obtain ⟨K,_,hk⟩ := lower e (riemannian_subdivision I)
  obtain ⟨C,c,hc⟩ := local_riemannian e I h
  refine ⟨max 1 (max K C),le_max_left _ _,fun x y => (hk x y).trans ?_,
    fun x y => (upper e c hc x y).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (nonneg e _)

end QINilpotent.PaperI.Examples.Paths
