module

public import QINilpotent.PaperII.Planes.Unit

/-! Compare two good projections along a single lifted line.
The horizontal identities on the entire image make it possible to
differentiate without choosing a common set of regular points. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}

structure Good (H : Stratified e D i c) (K : Stratified d D' j c') (f : G → N)
    (A : E →ₗ[ℝ] V) where
  proj : N →* G
  poly : G → E
  graph : Flow.Graph H d j proj A poly
  global : Flow.Global H K f proj poly

namespace Good

variable (p : Good H K f A) (q : Good H K f B)

noncomputable def frame (y : G) := diff e i p.poly y

omit [FiniteDimensional ℝ E] in
theorem polynomial : IsPoly e p.frame := p.graph.poly.diff H

theorem left (y : G) (v : V) : A (p.frame y v) = v := p.graph.section_diff y v

omit [FiniteDimensional ℝ E] in
theorem compare (m : n ∈ range f) (v : V) :
    p.frame (p.proj n) v = q.frame (q.proj n) (B (p.frame (p.proj n) v)) := by
  obtain ⟨Φ,h,r⟩ := p.global.flows v
  have eq : (fun t : ℝ => p.poly (p.proj n * e.exp (t • i v))) =
      fun t => q.poly (q.proj (Φ (t,n))) := by
    funext t
    rw [← h.proj]
    obtain ⟨x,u⟩ := r t n m
    rw [← u,← p.global.agree,q.global.agree]
  have dp := field_line H.smooth p.graph.poly.smooth (p.proj n) (i v) 0
  have z := Integration.map_velocity e q.graph.graded.cont (h.vel 0 n)
  rw [q.graph.graded.log,h.zero] at z
  have dq := H.velocity_eval q.graph.poly.smooth z
  rw [eq,zero_smul,e.zero,mul_one] at dp
  rw [h.zero,diff_smooth H.smooth i p.graph.poly.smooth] at dq
  simp only [frame,diff_smooth H.smooth i p.graph.poly.smooth,
    diff_smooth H.smooth i q.graph.poly.smooth,LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  exact dp.unique dq

end Good

end QINilpotent.PaperII.Planes
