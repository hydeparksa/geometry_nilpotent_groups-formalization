module

public import QINilpotent.PaperI.ReturnDrift.Theorem

/-! On one flow the uniform interval kernel suffices for a window with a strict power gain. Differentiating the interval average leaves only the two endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Hilbert μ} {u : ℕ → Hilbert μ} {s a b T : ℝ} (U : Areas.Flow μ)

open Areas (total total_cont total_deriv)

noncomputable def bulk (x : Hilbert μ) (T : ℝ) :=
  total (fun t => U.primitive t x) T

theorem primitive_cont (x : Hilbert μ) : Continuous (fun t => U.primitive t x) :=
  total_cont (U.continuous x)

theorem flow_bulk (x : Hilbert μ) (T t : ℝ) :
    U.T t (bulk U x T) = bulk U x (t+T) - bulk U x t - T • U.primitive t x := by
  let f (s : ℝ) := U.primitive s x
  have hc : Continuous f := primitive_cont U x
  unfold bulk Areas.total
  rw [← (U.T t).intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  have he (s : ℝ) : U.T t (U.primitive s x) = U.primitive (t+s) x - U.primitive t x := by
    rw [U.cocycle,add_sub_cancel_left]
  simp only [f,he]
  have ht : Continuous (fun s => f (t+s)) := hc.comp (continuous_const.add continuous_id)
  rw [intervalIntegral.integral_sub (ht.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,
    intervalIntegral.integral_comp_add_left f,add_zero]
  have q := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t (t+T))
  rw [← q,add_sub_cancel_left]

theorem bulk_derivative (x : Hilbert μ) (T : ℝ) :
    HasDerivAt (fun t : ℝ => U.T t (bulk U x T)) (U.primitive T x - T • x) 0 := by
  have p := primitive_cont U x
  have b := (total_deriv p (0+T)).comp_add_const 0 T
  have c := (total_deriv (U.continuous x) 0).const_smul T
  have z : U.primitive 0 x = 0 := by simp [Areas.Flow.primitive]
  have d := (b.fun_sub (total_deriv p 0)).fun_sub c
  simp_rw [flow_bulk]
  simpa only [zero_add,z,sub_zero,U.zero] using! d

noncomputable def intervalPotential (x : Hilbert μ) (T : ℝ) := -T⁻¹ • bulk U x T

theorem interval_derivative (x : Hilbert μ) (hT : 0 < T) :
    HasDerivAt (fun t : ℝ => U.T t (intervalPotential U x T))
      (x - T⁻¹ • U.primitive T x) 0 := by
  have h := (bulk_derivative U x T).const_smul (-T⁻¹)
  rw [neg_smul _ (U.primitive T x - T • x),smul_sub,inv_smul_smul₀ hT.ne',neg_sub] at h
  simp only [intervalPotential,map_smul]
  exact h

end QINilpotent.PaperI.Returns
