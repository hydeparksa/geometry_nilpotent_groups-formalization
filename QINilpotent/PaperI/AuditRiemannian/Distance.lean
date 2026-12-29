module

public import QINilpotent.PaperI.AuditRiemannian.Tensor

/-! The derivative of each left translation preserves the norm of every tangent vector, hence the length of every smooth path and the associated distance. -/
@[expose] public section
namespace QINilpotent.PaperI.Riemann
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E X}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (D : Diffeomorph I 𝓘(ℝ,W) G W ∞)

@[instance_reducible] noncomputable def bundle :
    RiemannianBundle (fun x : G => TangentSpace I x) := ⟨(metricTensor D).toRiemannianMetric⟩

theorem smooth_bundle : let _ := bundle D
    IsContMDiffRiemannianBundle I ∞ E (fun x : G => TangentSpace I x) := by
  intro b
  exact ⟨(metricTensor D).inner,(metricTensor D).contMDiff,fun _ _ _ => rfl⟩

theorem continuous_bundle : let _ := bundle D
    IsContinuousRiemannianBundle E (fun x : G => TangentSpace I x) := by
  intro b
  exact ⟨(metricTensor D).inner,(metricTensor D).contMDiff.continuous,fun _ _ _ => rfl⟩

theorem norm_left (a x : G) (v : TangentSpace I x) : let _ := bundle D
    ‖mfderiv I I (fun y => a*y) x v‖ₑ = ‖v‖ₑ := by
  intro b
  rw [eNorm_eq_nnNorm,eNorm_eq_nnNorm]
  apply congrArg ENNReal.ofNNReal
  apply NNReal.eq
  rw [coe_nnNorm,coe_nnNorm,norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
  change Real.sqrt (tensor D (a*x) (mfderiv I I (fun y => a*y) x v) (mfderiv I I (fun y => a*y) x v)) = Real.sqrt (tensor D x v v)
  rw [tensor_apply,tensor_apply,velocity_left]

theorem dist_left_le (a x y : G) : let _ := bundle D
    riemannianEDist I (a*x) (a*y) ≤ riemannianEDist I x y := by
  intro b
  have sm : ContMDiff I I ∞ (fun z => a*z) := contMDiff_const.mul contMDiff_id
  rw [riemannianEDist_def,riemannianEDist_def]
  apply le_iInf₂
  intro γ hγ
  let δ : Path (a*x) (a*y) := γ.map sm.continuous
  have hδ : ContMDiff (𝓡∂ 1) I 1 δ := (sm.of_le (by simp)).comp hγ
  apply (iInf₂_le δ hδ).trans
  apply MeasureTheory.lintegral_mono
  intro t
  change ‖mfderiv (𝓡∂ 1) I ((fun z => a*z) ∘ γ) t 1‖ₑ ≤ _
  rw [mfderiv_comp _ (sm.mdifferentiable (by simp) _) (hγ.mdifferentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply,norm_left D]

theorem dist_left (a x y : G) : let _ := bundle D
    riemannianEDist I (a*x) (a*y) = riemannianEDist I x y := by
  intro b
  exact (dist_left_le D a x y).antisymm (by
    simpa only [inv_mul_cancel_left] using dist_left_le D a⁻¹ (a*x) (a*y))

end QINilpotent.PaperI.Riemann
