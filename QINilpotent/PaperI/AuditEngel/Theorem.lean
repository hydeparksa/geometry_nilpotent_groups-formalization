module

public import QINilpotent.PaperI.AuditEngel.Frames
public import QINilpotent.PaperI.AuditManifold.Strips

/-! Paper I §19, the nonergodic mixture on a smooth left invariant Riemannian Lie group. The original map has smooth uniform bounds and each of the two fixed maps belongs to its rebasing hull. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

open Heis (Plane area)
open Paths
open Geometry MeasureTheory
open scoped NNReal
noncomputable local instance : MetricSpace G := Riemann.riemannianMetric e Engel.smooth
local instance : IsIsometricSMul G G := Riemann.isometric e Engel.smooth
noncomputable local instance : ChartedSpace L G := Riemann.atlas e
local instance : LieGroup 𝓘(ℝ,L) ∞ G := Riemann.lie e Engel.smooth
noncomputable local instance : RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,L) x) :=
  Riemann.riemannianBundle e Engel.smooth

theorem riemannian_geometry :
    SimplyConnectedSpace G ∧ Group.IsNilpotent G ∧ LieGroup 𝓘(ℝ,L) ∞ G ∧
    IsIsometricSMul G G ∧
    IsContMDiffRiemannianBundle 𝓘(ℝ,L) ∞ L (fun x : G => TangentSpace 𝓘(ℝ,L) x) ∧
    IsRiemannianManifold 𝓘(ℝ,L) G := by
  let _ := contractible_chart e
  exact ⟨inferInstance,Cuts.nilpotent C,inferInstance,inferInstance,Riemann.smooth e smooth,
    Riemann.riemannian e smooth⟩

theorem manifold_mixed :
    (∃ K : ℝ≥0, LipschitzWith K (F Real.pi) ∧ AntilipschitzWith K (F Real.pi)) ∧
    Function.Surjective (F Real.pi) ∧ ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (F Real.pi) ∧
    Hull.UniformFrames e e (fun _ : Unit => F Real.pi) ∧ IsProbabilityMeasure law ∧
    (∀ᵐ f ∂law, f ∈ closure (range (rebased (F Real.pi)))) ∧
    (∀ x, MeasurePreserving (fun f => rebased f x) law law) ∧
    (∃ B : Set (G → G), MeasurableSet B ∧ 0 < law B ∧ law B < 1 ∧
      ∀ x : G, ∀ᵐ f ∂law, rebased f x ∈ B ↔ f ∈ B) ∧
    ∃ T : L ≃ₗ[ℝ] L, (∀ v, ∫ u, velocity v u ∂law = T v) ∧
      (∀ i v, T v ∈ series C i ↔ v ∈ series C i) ∧
      (∀ i j v w, v ∈ series C i → w ∈ series C j →
        e.ad (T v) (T w) - T (e.ad v w) ∈ series C (i+j+2)) ∧
      ¬ ∃ U : L →ₗ[ℝ] L, (∀ v w, U (e.ad v w) = e.ad (U v) (U w)) ∧
        ∀ v, U v - T v ∈ series C 1 := by
  obtain ⟨⟨K,h⟩,s,t⟩ := mixed
  obtain ⟨B,k⟩ := Riemann.compare e smooth
  exact ⟨⟨_,k.bi e h⟩,h.surj,Riemann.smooth_map e s,uniform_frames _,t⟩

end QINilpotent.PaperI.Examples.Engel
