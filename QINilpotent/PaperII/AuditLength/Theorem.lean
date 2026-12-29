module

public import QINilpotent.PaperII.AuditLength.Group
public import QINilpotent.PaperII.AuditManifold.Distance
public import QINilpotent.Common.ManifoldLift.Theorem
public import QINilpotent.PaperII.AuditIntro.Norm

/-! The ordinary manifold statement supplies the exact horizontal metric,
compatible with the manifold topology, and a stratified model in this
metric. No choice of a second distance occurs in the statement. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Stratification
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] [FiniteDimensional ℝ E] (h : Stratification I j W c)
    (e : ExpChart G E)
    (a : ContMDiff 𝓘(ℝ,E) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,E) ∞ e.exp.symm)


@[instance_reducible] noncomputable def intrinsic (h : Stratification I j W c) :
    MetricSpace G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective _ (h.layers e a b).injective
  let _ := (h.layers e a b).metric
  have := (h.layers e a b).isometric
  exact Length.metric (h.layers e a b).stratified

include h in
theorem intrinsic_model :
    let _ := intrinsic e a b h
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    IsIsometricSMul G G ∧ (∀ x y, dist x y = cc I j x y) ∧
      ∃ D : Dilations G, Stratified e D ((e.tangent a b).toLinearMap.comp j) c := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective _ (h.layers e a b).injective
  let _ := (h.layers e a b).metric
  have := (h.layers e a b).isometric
  let H := (h.layers e a b).stratified
  exact ⟨Length.isometric H,fun x y => (cc_eq e a b j x y).symm,
    Length.dilations H,Length.stratified H⟩

end QINilpotent.PaperII.Audit.Stratification

namespace QINilpotent.PaperII.Audit.Stratification
open Module Set
open scoped ContDiff Manifold

variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [SimplyConnectedSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) G}
    {W : ℕ → Submodule ℝ (GroupLieAlgebra 𝓘(ℝ,E) G)} {c : ℕ}

attribute [local instance] Audit.lie_three

theorem exists_intrinsic (h : Stratification 𝓘(ℝ,E) j W c) :
    ∃ (e : ExpChart G E) (a : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp)
      (b : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.exp.symm),
      let _ := intrinsic e a b h
      let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
      IsIsometricSMul G G ∧ (∀ x y, dist x y = cc 𝓘(ℝ,E) j x y) ∧
        ∃ D : Dilations G, Stratified e D ((e.tangent a b).toLinearMap.comp j) c := by
  obtain ⟨e,a,b⟩ := SmoothExp.chart_of_lie E G h.nilpotent
  exact ⟨e,a,b,h.intrinsic_model e a b⟩

theorem norms (h : Stratification 𝓘(ℝ,E) j W c)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {j' : U →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ,E) G}
    (p : Function.Injective j') (r : j'.range = j.range) (F : G → G) :
    Bilipschitz 𝓘(ℝ,E) j F ↔ Bilipschitz 𝓘(ℝ,E) j' F := by
  obtain ⟨e,a,b,h'⟩ := h.exists_intrinsic
  let _ := intrinsic e a b h
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
  obtain ⟨s,_,D,H⟩ := h'
  have p' := (e.tangent a b).injective.comp p
  have : FiniteDimensional ℝ U := FiniteDimensional.of_injective
    ((e.tangent a b).toLinearMap.comp j') p'
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective _ H.injective
  rw [bilipschitz_iff e a b,bilipschitz_iff e a b]
  exact norm_independent H p' (by rw [LinearMap.range_comp,LinearMap.range_comp,r]) F

end QINilpotent.PaperII.Audit.Stratification
