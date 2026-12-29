module

public import QINilpotent.PaperII.AuditDistance.Separation

/-! Construct the metric and transport the given grading to the precise exponential-coordinate model used in both proofs. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Layers
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {W : ℕ → Submodule ℝ L} {c : ℕ}
    (h : Layers e i W c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

@[instance_reducible] noncomputable def metric : MetricSpace G :=
  MetricSpace.ofDistTopology (separation e i) (self e i) h.swap h.triangle h.open_iff h.separates

theorem isometric : let _ := h.metric; IsIsometricSMul G G := by
  let _ := h.metric
  exact ⟨fun a => Isometry.of_dist_eq (h.left a)⟩

noncomputable def dilations : let _ := h.metric; Dilations G := by
  let _ := h.metric
  refine ⟨fun r => if p : 0 < r then h.action r p else MulEquiv.refl G,fun {r} p x y => ?_⟩
  rw [dite_eq_left p]
  exact h.scale p x y

theorem stratified : let _ := h.metric; Stratified e h.dilations i c := by
  let _ := h.metric
  refine ⟨h.smooth,h.injective,?_,?_,?_⟩
  · intro r hr v
    unfold dilations
    simp only [dite_eq_left hr]
    exact h.dil_hor r v
  · rw [← h.eq_stratum,h.total]
  · rw [← h.eq_stratum,h.stop]

end QINilpotent.PaperII.Audit.Layers
