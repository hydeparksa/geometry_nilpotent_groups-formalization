module

public import QINilpotent.PaperII.AuditManifold.Velocity

/-! The chart-free and chart formulations give exactly the same lengths, infima and bilipschitz embeddings. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}
    [LieGroup I ∞ G] (e : ExpChart G E)
    (a : ContMDiff 𝓘(ℝ,E) I ∞ e.exp) (b : ContMDiff I 𝓘(ℝ,E) ∞ e.exp.symm)
    [FiniteDimensional ℝ E]
include a b

theorem horizontal_iff (x y : G) (s : ℝ) (γ : ℝ → G) (v : ℝ → V) :
    HorizontalArc I j x y s γ v ↔ Arc e ((e.tangent a b).toLinearMap.comp j)
      x y s (e.exp.symm ∘ γ) v := by
  constructor
  · intro l
    refine ⟨l.duration,l.ac _ b,l.speed,?_,by simpa using l.start,by simpa using l.finish⟩
    filter_upwards [l.horizontal] with t ht ht'
    exact (arc_velocity e a b γ (j (v t)) t).mpr (ht ht')
  intro l
  refine ⟨l.duration,?_,l.speed,?_,by simpa using l.start,by simpa using l.finish⟩
  · intro u hu
    have d := contMDiff_iff_contDiff.mp (hu.comp a)
    obtain ⟨R,k⟩ := l.ac.exists_bound
    obtain ⟨K,f⟩ := d.contDiffOn.exists_lipschitzOnWith
      (by simp) (convex_closedBall (0:E) R) (isCompact_closedBall _ _)
    have z := f.comp_absolutelyContinuousOnInterval
      (fun t ht => mem_closedBall_zero_iff.mpr (k t ht)) l.ac
    simpa [Function.comp_def] using z
  · filter_upwards [l.horizontal] with t ht ht'
    exact (arc_velocity e a b γ (j (v t)) t).mp (ht ht')

theorem cc_eq (j : V →ₗ[ℝ] GroupLieAlgebra I G) (x y : G) :
    cc I j x y = horizontalDist e ((e.tangent a b).toLinearMap.comp j) x y := by
  unfold cc horizontalDist
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨s,γ,v,l,w⟩
    exact ⟨s,_,v,(horizontal_iff e a b x y s γ v).mp l,w⟩
  · rintro ⟨s,f,v,l,w⟩
    refine ⟨s,e.exp ∘ f,v,(horizontal_iff e a b x y s _ v).mpr ?_,w⟩
    simpa [Function.comp_def] using l

theorem bilipschitz_iff (j : V →ₗ[ℝ] GroupLieAlgebra I G) (F : G → G) :
    Bilipschitz I j F ↔ bilipschitz e ((e.tangent a b).toLinearMap.comp j) F := by
  simp only [Bilipschitz,bilipschitz,intrinsicLip,cc_eq e a b j]

end QINilpotent.PaperII.Audit
