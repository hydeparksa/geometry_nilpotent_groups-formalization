module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A smooth function of a parameter and arbitrary continuous data
can be integrated on a compact set of data points. Smoothness is only
needed before the data are substituted. -/
@[expose] public section
namespace QINilpotent.Profile
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

universe u

variable {E Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : E × W → Z}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {K : Set Y} {f : Y → W}

noncomputable def partialF (P : E × W → Z) (p : E × W) :=
  fderiv ℝ (fun x => P (x,p.2)) p.1

theorem smooth_partial (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (partialF P) := by
  have sm : ContDiff ℝ ∞ (Function.uncurry (fun p : E × W => fun x => P (x,p.2))) :=
    h.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact sm.fderiv contDiff_fst (by simp)

variable [FiniteDimensional ℝ E] (hK : IsCompact K) (hf : Continuous f) (h : ContDiff ℝ ∞ P)
include hK hf h

theorem derivative (x : E) :
    HasFDerivAt (fun a => ∫ y in K, P (a,f y) ∂μ)
      (∫ y in K, partialF P (x,f y) ∂μ) x := by
  have cont (a : E) : Continuous (fun y => P (a,f y)) := h.continuous.comp (continuous_const.prodMk hf)
  have cd : Continuous (fun p : E × Y => partialF P (p.1,f p.2)) :=
    (smooth_partial h).continuous.comp (continuous_fst.prodMk (hf.comp continuous_snd))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn cd.continuousOn
  have c (z : E) : Continuous (fun y => partialF P (z,f y)) :=
    cd.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a y => P (a,f y)) (F' := fun a y => partialF P (a,f y))
    (bound := fun _ => C) (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun a => ((cont a).continuousOn.integrableOn_compact hK).aestronglyMeasurable)
    ((cont x).continuousOn.integrableOn_compact hK)
    ((c x).continuousOn.integrableOn_compact hK).aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun y hy a ha => hC (a,y) ⟨ha,hy⟩)
    (integrableOn_const hK.measure_lt_top.ne) (Eventually.of_forall fun y a _ => ?_)
  have sm : ContDiff ℝ ∞ (fun z => P (z,f y)) := h.comp (contDiff_id.prodMk contDiff_const)
  exact (sm.differentiable (by simp) a).hasFDerivAt

theorem smooth_integral :
    ContDiff ℝ ∞ (fun x => ∫ y in K, P (x,f y) ∂μ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing Z with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (derivative μ hK hf h x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative μ hK hf h x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun x => ∫ y in K, P (x,f y) ∂μ) =
      fun x => ∫ y in K, partialF P (x,f y) ∂μ from
        funext fun x => (derivative μ hK hf h x).fderiv]
    exact ih (smooth_partial h)

end QINilpotent.Profile
