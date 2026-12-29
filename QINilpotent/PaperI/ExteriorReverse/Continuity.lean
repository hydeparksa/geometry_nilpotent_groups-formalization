module

public import QINilpotent.PaperI.ExteriorCost.Charge
public import QINilpotent.PaperI.InnerIncrement.Identify

/-! Joint continuity of the reversed first increment. No norm on the
finite-dimensional row space is required. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {s : Rows e U} (A : Parallel e s) (strong : S.Strong)
    (α : L →ₗ[ℝ] U →ₗ[ℝ] Hilbert μ)
include strong
omit [IsProbabilityMeasure μ]

theorem reverse_continuous (v : U) : Continuous (fun g => A.m α S g v) := by
  refine Parallel.continuous_pair (T := A.forward strong α) (w := fun g => A.T g v)
    (fun z => ?_) (A.continuous v)
  let r (a : L × ℝ) := e.exp (a.2 • a.1)
  have hr : Continuous r := e.exp.continuous.comp (continuous_snd.smul continuous_fst)
  let T (a : L × ℝ) := (S.T (r a)).toLinearMap.comp (α a.1)
  have ct (w : U) : Continuous (fun a => T a w) := by
    let B (a : L × ℝ) := (S.T (r a)).comp (α.flip w).toContinuousLinearMap
    have hc : Continuous B := by
      apply (contDiff_zero (𝕜 := ℝ)).mp
      apply contDiff_clm_apply_iff.mpr
      intro x
      exact contDiff_zero.mpr ((strong (α x w)).comp hr)
    exact hc.clm_apply continuous_fst
  have hc : Continuous (Function.uncurry (fun x => A.along α S x z)) :=
    Parallel.continuous_pair (T := T) (w := fun a => A.T (r a)⁻¹ z) ct
      (fun f => (A.continuous z f).comp hr.inv)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).comp e.exp.symm.continuous

end Exterior

end QINilpotent.PaperI
