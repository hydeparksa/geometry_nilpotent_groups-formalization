module

public import QINilpotent.PaperI.AuditModel.Exponential
public import QINilpotent.PaperI.Classification.Theorem
public import QINilpotent.PaperI.CoarseMetric.Riemannian
public import QINilpotent.PaperI.AuditHull.Theorem

/-! Paper I, classification in manifold terminology. Both metrics are left invariant Riemannian distances. The only chart data are the two exponential diffeomorphisms with their one-parameter laws. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped ContDiff Manifold
open Bundle Manifold
universe u w
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E X} {J : ModelWithCorners ℝ F Y}
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace X G]
    [Group H] [MetricSpace H] [ChartedSpace Y H]
    [LieGroup I ∞ G] [LieGroup J ∞ H]
    [RiemannianBundle (fun x : G => TangentSpace I x)] [IsRiemannianManifold I G]
    [RiemannianBundle (fun x : H => TangentSpace J x)] [IsRiemannianManifold J H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]
    [Group.IsNilpotent G] [Group.IsNilpotent H]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    (A : Exponential I G L) (B : Exponential J H M)
include A B

theorem riemannian_classification (FR : Estimates.Heat.Input.{0,w}) :
    (∃ (f : G → H) (K c : ℝ), QuasiIsometry K c f) ↔
      ∃ f : G ≃* H, ContMDiff I J ∞ f ∧ ContMDiff J I ∞ f.symm := by
  let _ := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup J ∞ (G := H)
  have s := riemannian_subdivision I (M := G)
  have t := riemannian_subdivision J (M := H)
  constructor
  · rintro ⟨f,K,c,h⟩
    obtain ⟨g,p,q⟩ := iso_of_quasi (groupFiltration A.law) (groupFiltration B.law) FR s t h
    exact ⟨g.toMulEquiv,A.smooth_of_coordinates B p,B.smooth_of_coordinates A q⟩
  rintro ⟨g,p,q⟩
  let _ := A.chart.exp.symm.isClosedEmbedding.locallyCompactSpace
  let _ := B.chart.exp.symm.isClosedEmbedding.locallyCompactSpace
  exact ⟨g,quasi_of_iso s t ⟨g,p.continuous,q.continuous⟩⟩

theorem riemannian_hull {f : G → H} {K c : ℝ} (h : QuasiIsometry K c f) :
    ∃ (s : G → H) (C : ℝ), ContMDiff I J ∞ s ∧ (∀ x, dist (f x) (s x) ≤ C) ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : Hull.RegularHull μ A.chart B.chart),
      range T.map = closure (range (Geometry.rebased s)) ∧ IsCompact (range T.map) ∧
      Hull.Family.SmoothLimits A.chart B.chart (range T.map) ∧
      (∀ o, ContMDiff I J ∞ (T.map o)) ∧ Hull.UniformFrames A.chart B.chart T.map ∧
      ∀ o x, Hull.frame A.chart B.chart (T.map o) 0 0 x = T.jet (T.shift.act x o) := by
  let _ := topologicalGroup_of_lieGroup I ∞ (G := G)
  let _ := topologicalGroup_of_lieGroup J ∞ (G := H)
  obtain ⟨s,C,p,q,Ω,mΩ,μ,hμ,T,w,k,l,g,b,j⟩ := Hull.regular_ergodic_hull
    (groupFiltration A.law) (groupFiltration B.law)
    (riemannian_subdivision I) (riemannian_subdivision J) h
  exact ⟨s,C,A.smooth_of_coordinates B p,q,Ω,mΩ,μ,hμ,T,w,k,l,
    fun o => A.smooth_of_coordinates B (g o),b,j⟩

end QINilpotent.PaperI.Scaling
