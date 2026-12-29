module

public import QINilpotent.PaperI.AuditRiemannian.Frame

/-! The global logarithm gives a single chart for the concrete examples. The group operations are smooth in this chart, and an arbitrary Euclidean basis supplies the initial inner product. -/
@[expose] public section
namespace QINilpotent.PaperI.Riemann
open Module Set
open Filter Topology Scaling Bundle Manifold Metric
open scoped ContDiff Manifold RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L)

@[instance_reducible] noncomputable def atlas : ChartedSpace L G :=
  e.exp.symm.isOpenEmbedding.singletonChartedSpace

noncomputable def exponential : let _ := atlas e; Exponential 𝓘(ℝ,L) G L := by
  intro chart
  refine ⟨⟨e.exp.toEquiv,?_,contMDiff_isOpenEmbedding e.exp.symm.isOpenEmbedding⟩,e.line⟩
  apply ContMDiff.of_comp_isOpenEmbedding e.exp.symm.isOpenEmbedding
  change ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (e.exp.symm ∘ e.exp)
  rw [e.exp.symm_comp_self]
  exact contMDiff_id

theorem lie (law : ContDiff ℝ ∞ e.product) :
    let _ := atlas e; LieGroup 𝓘(ℝ,L) ∞ G := by
  intro chart
  have sm : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ e.exp := (exponential e).exp.contMDiff
  have inv : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ e.exp.symm := (exponential e).exp.symm.contMDiff
  have : IsManifold 𝓘(ℝ,L) ∞ G := e.exp.symm.isOpenEmbedding.isManifold_singleton
  refine { contMDiff_mul := ?_,contMDiff_inv := ?_ }
  · refine (sm.comp (law.contMDiff.comp ((inv.comp contMDiff_fst).prodMk_space
      (inv.comp contMDiff_snd)))).congr ?_
    intro z
    simp [ExpChart.product]
  · refine (sm.comp ((contDiff_id.neg.contMDiff).comp inv)).congr ?_
    intro z
    simp [e.neg]

variable [FiniteDimensional ℝ L]
noncomputable def euclidean : L ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

noncomputable def coordinates : let _ := atlas e
    Diffeomorph 𝓘(ℝ,L) 𝓘(ℝ,EuclideanSpace ℝ (Fin (finrank ℝ L)))
      G (EuclideanSpace ℝ (Fin (finrank ℝ L))) ∞ := by
  intro chart
  exact (exponential e).exp.symm.trans ⟨euclidean.toLinearEquiv.toEquiv,
    euclidean.contDiff.contMDiff,euclidean.symm.contDiff.contMDiff⟩

end QINilpotent.PaperI.Riemann
