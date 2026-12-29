module

public import QINilpotent.PaperII.AuditMetric.Arc

/-! The fundamental theorem of calculus along absolutely continuous horizontal curves gives an endpoint estimate for functions with bounded horizontal differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V] in
theorem curve_bound (law : smoothLaw e) {u : G → ℝ} (hu : smooth e u) {C : ℝ}
    (bd : ∀ g v, ‖field e (i v) u g‖ ≤ C * ‖v‖) {x y : G} {r : ℝ}
    (h : r ∈ costs e i x y) : ‖u y - u x‖ ≤ C * r := by
  obtain ⟨s,f,v,a,rfl⟩ := h
  obtain ⟨R,b⟩ := a.ac.exists_bound
  obtain ⟨K,k⟩ := (ContDiff.contDiffOn hu).exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:L) R) (isCompact_closedBall _ _)
  have ac := k.comp_absolutelyContinuousOnInterval
    (fun t ht => mem_closedBall_zero_iff.mpr (b t ht)) a.ac
  rw [← a.finish,← a.start]
  change ‖((u ∘ e.exp) ∘ f) s - ((u ∘ e.exp) ∘ f) 0‖ ≤ _
  rw [← ac.integral_deriv_eq_sub,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le a.duration,intervalIntegral.integral_of_le a.duration]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ac.intervalIntegrable_deriv.norm.1 (a.speed.const_mul C).1
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [a.horizontal] with t ht ht'
  rw [(chain law hu (ht ht')).deriv]
  exact bd _ _

omit [FiniteDimensional ℝ L] in
theorem test_bound (law : smoothLaw e) (u : Test e univ) (i : V →ₗ[ℝ] L) :
    ∃ C : ℝ, 0 < C ∧ ∀ g v, ‖field e (i v) u.val g‖ ≤ C * ‖v‖ := by
  let T (g : G) := (gradient e u.val g).comp i.toContinuousLinearMap
  have ct : Continuous T :=
    ((test_smooth u).gradient law).continuous.clm_comp continuous_const
  obtain ⟨C,c⟩ := (test_compact u).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨max 1 C,by positivity,fun g v => ?_⟩
  by_cases h : g ∈ tsupport u.val
  · exact ((T g).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((c g h).trans (le_max_right _ _)) (norm_nonneg _))
  have z : field e (i v) u.val g = 0 := by
    by_contra ne
    exact h (field_support law (test_smooth u) _ (subset_tsupport _ ne))
  rw [z,norm_zero]
  positivity

end QINilpotent.PaperII.Audit
