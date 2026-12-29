module

public import QINilpotent.PaperI.WordReadings.Measurable

/-! Every continuous finite-dimensional reading of the lift has bounded moments on short words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {O : Origins μ G} {f : Ω → G → V}

variable [IsProbabilityMeasure μ] (F : FirstPaths K O f)
include F

theorem FirstPaths.short {A : Type*} [AddCommGroup A] [Module ℝ A]
    (q : G → A) (ct : ∀ l : Dual ℝ A, Continuous (fun x => l (q x))) :
    LocalGrowth μ (cuts H O).size (fun w ω => q (lifted H f w ω)) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have := proper D
  obtain ⟨C,hC⟩ := lift_bound H.horizontal
  let R := (C * (K * (C : ℝ))) * 2
  intro l
  obtain ⟨b,hb⟩ := (isCompact_closedBall (1 : G) R).exists_bound_of_continuousOn
    (ct l).continuousOn
  have m (w : List V) : AEStronglyMeasurable (fun ω => l (q (lifted H f w ω))) μ :=
    (ct l).comp_aestronglyMeasurable (F.meas_lift H w)
  have bd (w : {w // (cuts H O).size w ≤ 2}) :
      ∀ᵐ ω ∂μ, ‖l (q (lifted H f w.val ω))‖ ≤ |b| := by
    filter_upwards with ω
    refine le_trans (hb _ (Metric.mem_closedBall.mpr ?_)) (le_abs_self _)
    rw [dist_comm]
    exact (travel_bound H hC (F.lip ω) w.val).trans
      (mul_le_mul_of_nonneg_left w.property (by positivity))
  refine ⟨fun w _ _ => MemLp.of_bound (m _) _ (bd w),_,.const _ (abs_nonneg b),
    fun w _ _ _ p _ _ => ?_⟩
  have h := eLpNorm_le_of_ae_bound (p := p) (m _) (bd w)
  rw [measure_univ,ENNReal.one_rpow,one_mul] at h
  have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [toReal_eLpNorm,ENNReal.toReal_ofReal (abs_nonneg _)] at t
  rwa [Real.rpow_zero,mul_one]

end QINilpotent.PaperI.Geometry
