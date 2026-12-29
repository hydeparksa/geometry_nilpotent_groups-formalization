module

public import QINilpotent.PaperI.EstimateEnergy.AveragePair
public import QINilpotent.PaperI.EstimateEnergy.Rows
public import QINilpotent.PaperI.EstimateEnergy.Recover
public import QINilpotent.PaperI.EstimateEnergy.InterchangeConvolution
public import QINilpotent.PaperI.EstimateEnergy.LocalIteration

/-! Controlling the second average by the local seminorm. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    (D : Dilations G) (A : GradedScale e)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [IsAddHaarMeasure ν] in
theorem realL2_exp [MeasurableSpace G] [BorelSpace G] (u : L → ℝ) (r : ℝ) :
    realL2 ((ν.map e.exp).restrict (e.exp '' closedBall 0 r)) (u ∘ e.exp.symm) =
      Real.sqrt (∫ x in closedBall 0 r, (u x)^2 ∂ν) := by
  rw [realL2,e.exp.measurableEmbedding.setIntegral_map,Set.preimage_image_eq _ e.exp.injective]
  simp

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L] in
theorem push_compact {t : ℝ} (ht : 0 < t) (η : Kernel e) :
    HasCompactSupport (A.push ht (asSchwartz η) : L → ℝ) := by
  have eq : (A.push ht (asSchwartz η) : L → ℝ) =
      (t^A.dim)⁻¹ • (value η ∘ (A.equiv (inv_pos.mpr ht).ne').toHomeomorph) := rfl
  rw [eq]
  exact ((value_compact η).comp_homeomorph _).smul_left

include D in
theorem average_pair_bound (η : Kernel e) (b m : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (W : 𝓢(L,ℝ) →L[ℝ] ℝ) {U : ℝ},
      (∀ K : Kernel e, UnitTest ν b m K →
        localNorm ν (leftSmooth C (asSchwartz K) W) ≤ U) →
      ∀ {R t : ℝ} (_hR : 0 < R) (ht : 0 < t) {K ψ : Kernel e} {x : L} {B : ℝ},
        Centred ν m K → value ψ = averaged ν (A.act R⁻¹) K (A.push ht (asSchwartz η)) x →
        Supported (closedBall 0 1) ψ → 0 < B → SmallTest (b + (finrank ℝ L + 1)) B ψ →
        |W (asSchwartz ψ)| ≤ (B * E) * U := by
  obtain ⟨E,hE,ev⟩ := recover_unit C ν D b m
  refine ⟨E,hE,?_⟩
  intro W U bound R t hR ht K ψ x B hK eq hs hB hb
  have hc := averaged_centred C ν D A hR hK (A.push ht (asSchwartz η)).continuous
    (push_compact A ht η) eq
  have h := ev W bound _ ⟨hs.smul B⁻¹,hb.scale hB,hc.smul ν _⟩
  rw [asSchwartz_smul,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB)] at h
  rw [mul_assoc]
  exact (inv_mul_le_iff₀ hB).mp h

variable [MeasurableSpace G] [BorelSpace G]

include D in
theorem average_agrees (W : 𝓢(L,ℝ) →L[ℝ] ℝ) (K η : Kernel e)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (x : L) {ψ : Kernel e}
    (eq : value ψ = averaged ν (A.act R⁻¹) K (A.push ht (asSchwartz η)) x) :
    scalarAverage (ν.map e.exp) A t (OrthogonalAction.reflect η)
      (leftSmooth C (A.push (inv_pos.mpr hR) (asSchwartz K)) W ∘ e.exp.symm)
      (e.exp x) = W (asSchwartz ψ) := by
  obtain ⟨f,hf,law⟩ := interchange_scalarAverage C ν D _ rfl A W K η hR ht x
  have he : f = asSchwartz ψ := by ext z; rw [asSchwartz_apply,eq,hf]
  exact law.trans (congrArg W he)

include C D in
theorem reflected_mass :
    ∃ η : Kernel e, ∫ g, (OrthogonalAction.reflect η).val g ∂ν.map e.exp = 1 := by
  have := haar_exp e D C.smooth ν
  obtain ⟨η,mass⟩ := unit_kernel (ν.map e.exp) e
  refine ⟨OrthogonalAction.reflect η,?_⟩
  rw [e.exp.measurableEmbedding.integral_map] at mass ⊢
  change (∫ x, value (OrthogonalAction.reflect (OrthogonalAction.reflect η)) x ∂ν) = 1
  simp only [reflect_value,neg_neg]
  exact mass

end QINilpotent.PaperI.Estimates.Heat.Energy
