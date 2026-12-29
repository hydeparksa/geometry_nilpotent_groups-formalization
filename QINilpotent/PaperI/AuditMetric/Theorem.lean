module

public import QINilpotent.PaperI.AuditMetric.Hom
public import QINilpotent.PaperI.SimplyConnected.Lie

/-! Paper I, introduction after main:classification. A topological group isomorphism has a global bilipschitz bound for the left invariant Riemannian distances. Continuity of the two metric tensors suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

open Examples.Paths
open scoped NNReal
universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)] [IsRiemannianManifold 𝓘(ℝ,E) G]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]
    [IsContinuousRiemannianBundle E (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle F (fun x : H => TangentSpace 𝓘(ℝ,F) x)]

include E F in
theorem bilipschitz_iso [Group.IsNilpotent G] [Group.IsNilpotent H]
    (f : G ≃* H) (h : Continuous f) (k : Continuous f.symm) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ LipschitzWith K f ∧ AntilipschitzWith K f := by
  obtain ⟨A⟩ := exponential E G
  obtain ⟨B⟩ := exponential F H
  obtain ⟨_,p⟩ := compare_riemannian A.chart _ A
  obtain ⟨_,q⟩ := compare_riemannian B.chart _ B
  exact p.bilipschitz q f h k

attribute [local instance] SmoothExp.Origin.smooth_three

theorem bilipschitz_lie_iso
    (n : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G))
    (m : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,F) H))
    (f : G ≃* H) (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (k : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f.symm) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ LipschitzWith K f ∧ AntilipschitzWith K f := by
  have := (nilpotence E G).mpr n
  have := (nilpotence F H).mpr m
  exact bilipschitz_iso (E := E) (F := F) f h.continuous k.continuous

end QINilpotent.PaperI.Main
