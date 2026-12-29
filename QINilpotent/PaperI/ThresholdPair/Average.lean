module

public import QINilpotent.PaperI.ThresholdPair.Flow

/-! The negative average of a based increment gives an approximate primitive. Its derivative has an exact endpoint error. -/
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

noncomputable def approx (e : ExpChart G L) (S : Action G E) (Y : L) (v : E) (r : ℝ) :=
  (-r⁻¹) • (∫ t : ℝ in 0..r, inc e S Y v t)

noncomputable def defect (e : ExpChart G L) (S : Action G E) (Y : L) (v : E) (r : ℝ) :=
  r⁻¹ • inc e S Y v r

theorem translate_deriv {f : ℝ → E} (hf : Continuous f) (r : ℝ) :
    HasDerivAt (fun t => ∫ s : ℝ in 0..r, f (t+s)) (f r - f 0) 0 := by
  let F := fun t => ∫ s : ℝ in 0..t, f s
  have h (t) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have eq (t : ℝ) : ∫ s : ℝ in 0..r, f (t+s) = F (t+r) - F t := by
    rw [intervalIntegral.integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  simp_rw [eq]
  have k := (h (0+r)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).add_const r)
  simpa only [zero_add,one_smul,Function.comp_def] using k.fun_sub (h 0)

include hS

theorem translated (Y : L) (v : E) (r t : ℝ) :
    S.T (e.exp (t • Y)) (∫ s : ℝ in 0..r, inc e S Y v s) =
      (∫ s : ℝ in 0..r, inc e S Y v (t+s)) - r • inc e S Y v t := by
  have hf := inc_cont hS e Y v
  have eq (s : ℝ) : S.T (e.exp (t • Y)) (inc e S Y v s) =
      inc e S Y v (t+s) - inc e S Y v t := by rw [inc_add hS,add_sub_cancel_left]
  rw [← (S.T _).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
  simp_rw [eq]
  have hc : Continuous (fun x => inc e S Y v (t + x)) := hf.comp (continuous_const.add continuous_id')
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero]

theorem approx_deriv (Y : L) (v : E) {r : ℝ} (hr : 0 < r) :
    S.HasD e Y (approx e S Y v r) (v - defect e S Y v r) := by
  have h := translate_deriv (inc_cont hS e Y v) r
  have d := inc_deriv (e := e) hS Y v 0
  rw [inc_zero,sub_zero] at h
  rw [zero_smul,e.zero,S.one] at d
  unfold Action.HasD approx
  simp_rw [map_smul (S.T _),translated hS]
  have k := (h.fun_sub (d.const_smul r)).const_smul (-r⁻¹)
  have eq : -r⁻¹ • (inc e S Y v r - r • v) = v - defect e S Y v r := by
    rw [neg_smul,smul_sub,inv_smul_smul₀ hr.ne',neg_sub,defect]
  rw [eq] at k
  exact k

end Threshold

end QINilpotent.PaperI
