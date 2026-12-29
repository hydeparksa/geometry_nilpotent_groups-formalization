module

public import QINilpotent.PaperI.EstimateFR.Test
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Transposition of the spatial and time derivatives on the open
positive half-space. Integrability is only required over compact sets
away from the initial singularity. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c) (X : ι → L)
    {P : Operator ι} {s : ℝ → 𝓢(L, ℝ)}
    (hs : ContDiffOn ℝ ∞ (joint s) (future L)) (φ : TimeTest e)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem test_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L × ℝ → E} {g : L × ℝ → ℝ} (hf : ContinuousOn f (future L))
    (hg : Continuous g) (ht : tsupport g ⊆ tsupport φ.val) :
    Integrable (fun p => g p • f p) (ν.prod volume) := by
  apply (ContinuousOn.integrableOn_compact (μ := ν.prod volume)
    (show IsCompact (tsupport φ.val) from φ.compact)
    (hg.continuousOn.smul (hf.mono φ.positive))).integrable_of_forall_notMem_eq_zero
  intro p hp
  change g p • f p = 0
  rw [image_eq_zero_of_notMem_tsupport (fun h => hp (ht h)),zero_smul]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem test_mul {f g : L × ℝ → ℝ} (hf : ContinuousOn f (future L))
    (hg : Continuous g) (ht : tsupport g ⊆ tsupport φ.val) :
    Integrable (fun p => f p * g p) (ν.prod volume) := by
  simpa only [smul_eq_mul,mul_comm] using test_int ν φ hf hg ht

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem smooth_time {f : L × ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (future L)) :
    ContDiffOn ℝ ∞ (time f) (future L) :=
  (h.fderiv_of_isOpen future_open (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply
    contDiffOn_const

include hs

omit [IsTopologicalGroup G] in
theorem time_ibp :
    (∫ p, joint s p * time φ.val p ∂ν.prod volume) =
      -(∫ p, time (joint s) p * φ.val p ∂ν.prod volume) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := joint s) (g := φ.val) (v := (0,1))
    (test_mul ν φ (smooth_time hs).continuousOn (show Continuous φ.val from φ.smooth.continuous) Subset.rfl)
    (test_mul ν φ hs.continuousOn φ.time_continuous φ.time_support)
    (test_mul ν φ hs.continuousOn (show Continuous φ.val from φ.smooth.continuous) Subset.rfl)
    (fun p hp => (hs.differentiableOn (by simp)).differentiableAt
      (future_open.mem_nhds (φ.positive hp)))
    (fun p _ => φ.smooth.differentiable (by simp) p)

theorem space_ibp (P : Operator ι) :
    (∫ p, joint s p * φ.space H.central X P p ∂ν.prod volume) =
      (∫ p, spatial H.central X P s p * φ.val p ∂ν.prod volume) := by
  rw [integral_prod_symm _
      (test_mul ν φ hs.continuousOn (φ.space_continuous _ _) (φ.space_support _ _)),
    integral_prod_symm _
      (test_mul ν φ (spatial_smooth H.central X P future_open hs).continuousOn
        (show Continuous φ.val from φ.smooth.continuous) Subset.rfl)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp_rw [TimeTest.space_apply]
  exact (spatial_adjoint ν H X P (s t) (φ.slice t)).symm

theorem transpose_ibp (P : Operator ι) :
    (∫ p, φ.transpose H.central X P p * joint s p ∂ν.prod volume) =
      (∫ p, φ.val p • (spatial H.central X P s p + time (joint s) p) ∂ν.prod volume) := by
  simp only [TimeTest.transpose,smul_eq_mul,mul_comm (φ.val _),mul_comm _ (joint s _),
    mul_sub,add_mul]
  rw [integral_sub
      (test_mul ν φ hs.continuousOn (φ.space_continuous _ _) (φ.space_support _ _))
      (test_mul ν φ hs.continuousOn φ.time_continuous φ.time_support),
    integral_add
      (test_mul ν φ (spatial_smooth H.central X P future_open hs).continuousOn
        (show Continuous φ.val from φ.smooth.continuous) Subset.rfl)
      (test_mul ν φ (smooth_time hs).continuousOn (show Continuous φ.val from φ.smooth.continuous) Subset.rfl),
    space_ibp ν H X hs φ P,time_ibp ν hs φ,sub_neg_eq_add]

end Heat

end QINilpotent.PaperI.Estimates
