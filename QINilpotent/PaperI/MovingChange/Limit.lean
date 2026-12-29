module

public import QINilpotent.PaperI.MovingChange.Component

/-! Integration over the ergodic components turns convergence on
rays into a test for a prescribed value of the first marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω : Type u} [TopologicalSpace Ω] {T : Motion G Ω}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    (P : Split C) (Q : Split D)

namespace Samples
variable (F : Samples T e d)
variable [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : ProbabilityMeasure Ω}
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    {σ : Measure K} [IsProbabilityMeasure σ] [CompactSpace K] (a : T.Resolution μ σ)

omit [FiniteDimensional ℝ L] [BorelSpace K] [IsProbabilityMeasure σ] [CompactSpace K] in
theorem first_cont (x : P.Layer 0) :
    Continuous (fun k => (F.first P Q (a.law k) x).val) := by
  have hc := (ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨F.jet,F.jet_cont⟩ : C(Ω,L →L[ℝ] M))).comp a.cont
  exact (Q.pr 0).continuous_of_finiteDimensional.comp
    (hc.clm_apply (continuous_const (y := x.val)))

variable [SecondCountableTopology Ω] [IsIsometricSMul H H] (v : Subdivision H)
    (x : P.Layer 0) (y : Q.Layer 0)
include v

omit [CompactSpace K] in
theorem error_limit :
    Tendsto (fun n => ∫ z, F.error Q x.val y.val n z ∂(μ : Measure Ω)) atTop
      (𝓝 (∫ k, ‖(F.first P Q (a.law k) x).val - y.val‖ ∂σ)) := by
  obtain ⟨B,hB⟩ := F.bound Q x.val y.val
  simp_rw [a.formula]
  apply tendsto_integral_of_dominated_convergence (fun _ => B) _ (integrable_const B)
  · intro n
    refine ae_of_all _ fun k => ?_
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := (a.law k : Measure Ω))
        (f := F.error Q x.val y.val n) (ae_of_all _ (hB n))
  · filter_upwards [a.erg] with k hk
    have t := F.component P Q (a.inv k) hk v x
    refine ((t.sub (.const y.val)).norm (p := 1) le_rfl (by simp)).congr' ?_
    refine Eventually.of_forall fun n => ?_
    exact lpNorm_one_eq_integral_norm ((F.slope_cont Q x.val n).sub
      (continuous_const (y := y.val))).aestronglyMeasurable
  intro n
  exact ((ProbabilityMeasure.continuous_integral_of_compactSpace
    (F.error Q x.val y.val n)).comp a.cont).aestronglyMeasurable

theorem error_zero_iff :
    Tendsto (fun n => ∫ z, F.error Q x.val y.val n z ∂(μ : Measure Ω)) atTop (𝓝 0) ↔
      ∀ᵐ k ∂σ, F.first P Q (a.law k) x = y := by
  have t := F.error_limit P Q a v x y
  have z : (∫ k, ‖(F.first P Q (a.law k) x).val - y.val‖ ∂σ) = 0 ↔
      ∀ᵐ k ∂σ, F.first P Q (a.law k) x = y := by
    have hc : Continuous (fun k => ‖(F.first P Q (a.law k) x).val - y.val‖) :=
      ((F.first_cont P Q a x).sub continuous_const).norm
    rw [integral_eq_zero_iff_of_nonneg (μ := σ) (fun _ => norm_nonneg _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [EventuallyEq,Pi.zero_apply,norm_eq_zero,sub_eq_zero,Subtype.val_inj]
  exact ⟨fun s => z.mp (tendsto_nhds_unique t s), fun s => (z.mpr s) ▸ t⟩

end Samples

end QINilpotent.PaperI.Moving
