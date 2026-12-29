module

public import QINilpotent.PaperI.AuditRiemannian.Distance

/-! The associated distance is finite by connectedness and recovers the original topology. All left translations are isometries. -/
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

theorem finite_edist {A : Type*} [EMetricSpace A] [PreconnectedSpace A] (x y : A) :
    edist x y ≠ ⊤ := by
  rw [edist_comm,← lt_top_iff_ne_top,← mem_eball]
  exact isPreconnected_univ.subset_isClopen isClopen_eball_top ⟨x,mem_univ _,by simp⟩ (mem_univ y)

@[instance_reducible] noncomputable def metric : MetricSpace G := by
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  have := D.toHomeomorph.symm.t3Space
  have : ConnectedSpace G := D.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let _ := bundle D
  have := continuous_bundle D
  let _ := EMetricSpace.ofRiemannianMetric I G
  exact EMetricSpace.toMetricSpace finite_edist

theorem realised :
    let _ := bundle D
    let _ := metric D
    IsRiemannianManifold I G := by
  intro b m
  exact ⟨fun _ _ => rfl⟩

theorem left : let _ := metric D; IsIsometricSMul G G := by
  intro m
  exact ⟨fun a x y => dist_left D a x y⟩

end QINilpotent.PaperI.Riemann
