module

public import QINilpotent.PaperI.EstimateFlux.Affine
public import QINilpotent.PaperI.EstimateFlux.Size

/-! Change variables in the moment of a translated average. When the test
varies, the support remains in one fixed compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

section Compact

variable {X Y E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {K : Set X} {S : Set Y} {f : X → Y → E}

theorem compact_parameter_swap (hK : IsCompact K) (hS : IsCompact S)
    (hf : Continuous (Function.uncurry f))
    (hs : ∀ x ∉ K, ∀ y ∈ S, f x y = 0) :
    (∫ x, ∫ y in S, f x y ∂ν ∂μ) = ∫ y in S, ∫ x, f x y ∂μ ∂ν := by
  have int : Integrable (Function.uncurry f) ((μ.restrict K).prod (ν.restrict S)) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (hK.prod hS)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx =>
    setIntegral_eq_zero_of_forall_eq_zero (hs x hx)),integral_integral_swap int]
  exact setIntegral_congr_fun hS.measurableSet fun y hy =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hs x hx y hy)

end Compact

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {f : L → ℝ} {p : L → ℂ} {m : ℕ}

theorem straight_pairing (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hp : Poly m p) (y : L) :
    (∫ x, straightAverage f x (0-y) • p x ∂ν) =
    ∫ t in Icc (0 : ℝ) 1, ∫ z, f z • p (z + t • y) ∂ν := by
  let S := Icc (0 : ℝ) 1
  let T (z : L × ℝ) := z.1 - z.2 • (0-y)
  let K := T '' (tsupport f ×ˢ S)
  have hK : IsCompact K := (cf.isCompact.prod isCompact_Icc).image
    (continuous_fst.sub (continuous_snd.smul continuous_const))
  let g (x : L) (t : ℝ) := f (x + t • (0-y)) • p x
  have cg : Continuous (Function.uncurry g) :=
    (hf.continuous.comp (continuous_fst.add
      (continuous_snd.smul continuous_const))).smul (hp.smooth.continuous.comp continuous_fst)
  have sg (x : L) (hx : x ∉ K) (t : ℝ) (ht : t ∈ S) : g x t = 0 := by
    have no : x + t • (0-y) ∉ tsupport f := by
      intro h
      exact hx ⟨(x + t • (0-y),t),⟨h,ht⟩,add_sub_cancel_right _ _⟩
    unfold g
    rw [image_eq_zero_of_notMem_tsupport no,zero_smul]
  simp only [straightAverage,← integral_smul_const]
  rw [compact_parameter_swap (μ := ν) (ν := volume) hK isCompact_Icc cg sg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  have eq := integral_add_right_eq_self (μ := ν) (fun z => f z • p (z + t • y)) (t • (0-y))
  simpa only [g,zero_sub,smul_neg,neg_add_cancel_right] using eq

theorem straight_poly (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (hp : Poly m p) :
    Poly m (fun y => ∫ x, straightAverage f x (0-y) • p x ∂ν) := by
  let S := Icc (0 : ℝ) 1
  let K := tsupport f
  let F (z : ℝ × L) := f z.2
  have hK : IsCompact (S ×ˢ K) := isCompact_Icc.prod cf.isCompact
  have a : Continuous F := hf.continuous.comp continuous_snd
  have poly := poly_average (volume.prod ν) hK continuous_snd continuous_fst a hp
  have eq (y : L) : (∫ x, straightAverage f x (0-y) • p x ∂ν) =
      ∫ z in S ×ˢ K, F z • p (z.2 + z.1 • y) ∂volume.prod ν := by
    rw [straight_pairing ν hf cf hp,setIntegral_prod _
      (integrable_average hK continuous_snd continuous_fst a hp y)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    dsimp only [F]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  rw [funext eq]
  exact poly

end QINilpotent.PaperI.Estimates
