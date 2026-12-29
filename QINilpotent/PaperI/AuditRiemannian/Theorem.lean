module

public import QINilpotent.PaperI.AuditRiemannian.Metric
public import QINilpotent.PaperI.AuditRiemannian.Exponential

/-! A genuine smooth left invariant Riemannian metric on any finite-dimensional smooth exponential model, uniformly comparable to the polygon distance. -/
@[expose] public section
namespace QINilpotent.PaperI.Riemann
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

open Examples.Paths

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (e : ExpChart G L) (law : ContDiff ℝ ∞ e.product)

@[instance_reducible] noncomputable def riemannianMetric : MetricSpace G :=
  let _ := atlas e
  let _ := lie e law
  metric (coordinates e)

@[instance_reducible] noncomputable def riemannianBundle :
    let _ := atlas e; RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,L) x) :=
  let _ := atlas e
  let _ := lie e law
  bundle (coordinates e)

theorem isometric : let _ := riemannianMetric e law; IsIsometricSMul G G := by
  let _ := atlas e
  let _ := lie e law
  exact Riemann.left (coordinates e)

theorem riemannian :
    let _ := atlas e
    let _ := riemannianMetric e law
    let _ := riemannianBundle e law
    IsRiemannianManifold 𝓘(ℝ,L) G := by
  let _ := atlas e
  let _ := lie e law
  exact realised (coordinates e)

theorem smooth :
    let _ := atlas e
    let _ := lie e law
    let _ := riemannianBundle e law
    IsContMDiffRiemannianBundle 𝓘(ℝ,L) ∞ L (fun x : G => TangentSpace 𝓘(ℝ,L) x) := by
  let _ := atlas e
  let _ := lie e law
  exact smooth_bundle (coordinates e)

theorem compare :
    let _ := riemannianMetric e law
    ∃ B, Comparison e B := by
  let _ := atlas e
  let _ := lie e law
  let _ := riemannianMetric e law
  let _ := riemannianBundle e law
  have := riemannian e law
  have := isometric e law
  have := continuous_bundle (coordinates e)
  exact compare_riemannian e _ (exponential e)

theorem subdivision :
    let _ := riemannianMetric e law
    Subdivision G := by
  let _ := atlas e
  let _ := riemannianMetric e law
  let _ := riemannianBundle e law
  have := riemannian e law
  exact riemannian_subdivision 𝓘(ℝ,L)

omit [FiniteDimensional ℝ L] in
theorem smooth_map {f : G → G} (h : ContDiff ℝ ∞ (fun v => e.exp.symm (f (e.exp v)))) :
    let _ := atlas e
    ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ f := by
  let _ := atlas e
  exact ((exponential e).exp.contMDiff.comp
    (h.contMDiff.comp (exponential e).exp.symm.contMDiff)).congr (by
      intro g
      change f g = e.exp (e.exp.symm (f (e.exp (e.exp.symm g))))
      simp)

end QINilpotent.PaperI.Riemann
