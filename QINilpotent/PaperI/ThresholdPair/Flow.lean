module

public import QINilpotent.PaperI.MarkGauge.Brackets

/-! A based additive increment on a single exponential line is the integral of the translates of its velocity. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)

noncomputable def inc (e : ExpChart G L) (S : Action G E) (Y : L) (v : E) (t : ℝ) :=
  ∫ s : ℝ in 0..t, S.T (e.exp (s • Y)) v

omit [CompleteSpace E] in
theorem inc_zero : inc e S Y v 0 = 0 := by rw [inc,intervalIntegral.integral_same]

omit [TopologicalSpace G] in
theorem proj_norm (M : Space S) (x : E) : ‖M.P x‖ ≤ ‖x‖ := M.W.norm_starProjection_apply_le _

include hS

omit [CompleteSpace E] in
theorem line_cont (e : ExpChart G L) (Y : L) (v : E) :
    Continuous (fun t : ℝ => S.T (e.exp (t • Y)) v) :=
  (hS v).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))

theorem inc_deriv (Y : L) (v : E) (t : ℝ) :
    HasDerivAt (inc e S Y v) (S.T (e.exp (t • Y)) v) t := by
  have hc := line_cont hS e Y v
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem inc_cont (e : ExpChart G L) (Y : L) (v : E) :
    Continuous (inc e S Y v) :=
  continuous_iff_continuousAt.mpr fun t => (inc_deriv hS Y v t).continuousAt

theorem inc_add (Y : L) (v : E) (t s : ℝ) :
    inc e S Y v (t+s) = inc e S Y v t + S.T (e.exp (t • Y)) (inc e S Y v s) := by
  have hc := line_cont hS e Y v
  unfold inc
  rw [← (S.T (e.exp (t • Y))).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  simp_rw [← S.mul,← e.line]
  rw [intervalIntegral.integral_comp_add_left (fun x => S.T (e.exp (x • Y)) v),add_zero]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm

theorem inc_primitive (dv : S.HasD e Y u v) (t : ℝ) :
    inc e S Y v t = S.T (e.exp (t • Y)) u - u := by
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dv.line s)
    ((line_cont hS e Y v).intervalIntegrable 0 t)
  simpa only [zero_smul,e.zero,S.one,inc] using k

theorem projected (M : Space S) (Y : L) (v : E) (t : ℝ) :
    inc e S Y (M.P v) t = M.P (inc e S Y v t) := by
  unfold inc
  rw [← M.P.intervalIntegral_comp_comm ((line_cont hS e Y v).intervalIntegrable _ _)]
  simp_rw [M.comm]

theorem primitive_proj (M : Space S) (dv : S.HasD e Y u (M.P v)) (t : ℝ) :
    S.T (e.exp (t • Y)) u - u = M.P (inc e S Y v t) := by
  rw [← inc_primitive hS dv,projected hS]

end Threshold

end QINilpotent.PaperI
