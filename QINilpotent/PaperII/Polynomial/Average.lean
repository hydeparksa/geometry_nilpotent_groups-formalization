module

public import QINilpotent.PaperII.Polynomial.ChartTest
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact parameter integrals used for primitives of mean-zero
tests. Ordinary derivatives can be computed before integration. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {f : L → Y → ℝ} {S : Set Y}

theorem smooth_integral (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (k : IsCompact S) :
    ContDiff ℝ ∞ (fun x => ∫ y in S, f x y ∂ν) :=
  ContDiff.parametric_integral k Subset.rfl k.measure_lt_top.ne h

theorem derivative_integral (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (k : IsCompact S) (x v : L) :
    fderiv ℝ (fun z => ∫ y in S, f z y ∂ν) x v =
      ∫ y in S, fderiv ℝ (fun z => f z y) x v ∂ν := by
  have der := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := ν) (f := f) (x₀ := x)
    univ_mem k k.measure_lt_top.ne (Subset.rfl : S ⊆ S) (h.of_le (by simp)).contDiffOn
  rw [der.fderiv]
  apply ContinuousLinearMap.integral_apply
  have c : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => f z y) x) :=
    (h.comp (contDiff_snd.prodMk contDiff_fst)).fderiv contDiff_const (by simp)
  exact c.continuous.continuousOn.integrableOn_compact k

variable {p : L → ℝ}

noncomputable def straightAverage (p : L → ℝ) (x w : L) :=
  ∫ t in Icc (0 : ℝ) 1, p (x + t • w)

theorem straight_smooth (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (Function.uncurry (straightAverage p)) := by
  apply smooth_integral volume (f := fun z : L × L => fun t : ℝ => p (z.1 + t • z.2)) _ isCompact_Icc
  exact hp.comp (contDiff_fst.fst.add (contDiff_snd.smul contDiff_fst.snd))

theorem straight_derivative (hp : ContDiff ℝ ∞ p) (x w : L) :
    fderiv ℝ (fun z => straightAverage p z w) x w = p (x+w) - p x := by
  let f (z : L) (t : ℝ) := p (z + t • w)
  have sm : ContDiff ℝ ∞ (Function.uncurry f) :=
    hp.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  rw [show (fun z => straightAverage p z w) = (fun z => ∫ t in Icc (0:ℝ) 1, f z t) from rfl,
    derivative_integral volume sm isCompact_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have der (t : ℝ) : fderiv ℝ (fun z => f z t) x w = fderiv ℝ p (x + t • w) w := by
    exact congrArg (fun T : L →L[ℝ] ℝ => T w)
      ((((hp.differentiable (by simp) _).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add_const (t • w))).fderiv)
  simp_rw [der]
  have dt (t : ℝ) : HasDerivAt (f x) (fderiv ℝ p (x + t • w) w) t := by
    have d := (hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const w).const_add x)
    simpa only [one_smul] using! d
  have hc : Continuous (fun t : ℝ => fderiv ℝ p (x+t • w) w) :=
    ((hp.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dt t) (hc.intervalIntegrable _ _)]
  simp [f]

end QINilpotent.PaperII.Weak
