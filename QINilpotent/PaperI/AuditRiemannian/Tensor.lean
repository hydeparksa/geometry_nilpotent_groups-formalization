module

public import QINilpotent.PaperI.AuditRiemannian.Frame

/-! A smooth metric tensor obtained from translated velocities. The choice of Euclidean coordinates need not be isometric for the original norm. -/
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

noncomputable def tensor (x : G) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  let _ : IsNormableSpace ℝ (TangentSpace I x) := inferInstanceAs (IsNormableSpace ℝ E)
  exact (innerSL ℝ (E := W)).bilinearComp (velocity D x).toContinuousLinearMap
    (velocity D x).toContinuousLinearMap

theorem tensor_apply (x : G) (v w : TangentSpace I x) :
    tensor D x v w = ⟪velocity D x v,velocity D x w⟫ := rfl

theorem tensor_bounded (x : G) : Bornology.IsVonNBounded ℝ
    {v : TangentSpace I x | tensor D x v v < 1} := by
  refine ((NormedSpace.isVonNBounded_ball ℝ W 1).image
    (velocity D x).symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨velocity D x v,?_,(velocity D x).symm_apply_apply _⟩
  rw [mem_ball,dist_zero_right,norm_eq_sqrt_real_inner,← tensor_apply]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hv)

noncomputable def gram (p : E →L[ℝ] W) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ (E := W)).bilinearComp p p

theorem gram_smooth :
    ContDiff ℝ ∞ (gram (E := E) (W := W)) := by
  change ContDiff ℝ ∞ fun p : E →L[ℝ] W =>
    ((ContinuousLinearMap.compL ℝ E W ℝ).flip p).comp ((innerSL ℝ).comp p)
  fun_prop

theorem tensor_coordinates (a x : G) (hx : x ∈ (chartAt X a).source) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : G => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) a
      ⟨x,tensor D x⟩).2 = gram (fields D a x) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,fields,
    inTangentCoordinates,tensor_apply,gram,velocity_apply,hx]
  rfl

noncomputable def metricTensor :
    ContMDiffRiemannianMetric I ∞ E (fun x : G => TangentSpace I x) where
  inner := tensor D
  symm _ _ _ := real_inner_comm _ _
  pos x v hv := by
    rw [tensor_apply]
    exact real_inner_self_pos.mpr (fun h => hv ((velocity D x).injective
      (h.trans (map_zero _).symm)))
  isVonNBounded := tensor_bounded D
  contMDiff := by
    intro a
    rw [contMDiffAt_section_iff]
    apply (gram_smooth.contMDiff.contMDiffAt.comp a (fields_smooth D a)).congr_of_eventuallyEq
    filter_upwards [(chartAt X a).open_source.mem_nhds (mem_chart_source X a)] with x hx
    exact tensor_coordinates D a x hx

end QINilpotent.PaperI.Riemann
