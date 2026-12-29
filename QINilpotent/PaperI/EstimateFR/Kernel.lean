module

public import QINilpotent.PaperI.EstimateFR.Equation

/-! The complex heat-kernel conclusions used from Fischer and
Ruzhansky. Projecting to the real part suffices for real operators. -/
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
    {P : Operator ι} {d : ℕ} {A : GradedScale e}

/-- The positive-time part of Theorem 2.8, restricted to scaling from
time one, total mass at time one, and real tests supported away from
time zero. Values of the kernel for non-positive times are immaterial. -/
structure KernelData (A : GradedScale e) (ν : Measure L) (C : CentralFiltration e c)
    (X : ι → L) (P : Operator ι) (d : ℕ) where
  kernel : ℝ → 𝓢(L, ℂ)
  mass : (∫ x, kernel 1 x ∂ν) = 1
  scale : ∀ r : ℝ, 0 < r → ∀ x, kernel (r^d) (A.act r x) = (r^A.dim)⁻¹ • kernel 1 x
  smooth : ContDiffOn ℝ ∞ (fun p : L × ℝ => kernel p.2 p.1) (future L)
  weak : ∀ φ : TimeTest e,
    (∫ p, φ.transpose C X P p • kernel p.2 p.1 ∂ν.prod volume) = 0

namespace KernelData
variable {ν X H} (K : KernelData A ν H.central X P d)

noncomputable def real (K : KernelData A ν H.central X P d) (t : ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (K.kernel t)

theorem real_mass : (∫ x, K.real 1 x ∂ν) = 1 := by
  have h := Complex.reCLM.integral_comp_comm ((K.kernel 1).integrable (μ := ν))
  rw [K.mass] at h
  exact h

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem real_scale (r : ℝ) (hr : 0 < r) : K.real (r^d) = A.push hr (K.real 1) := by
  ext x
  have h := K.scale r hr (A.act r⁻¹ x)
  rw [A.inverse hr.ne'] at h
  rw [A.push_apply]
  change Complex.reCLM (K.kernel _ _) = _
  rw [h,map_smul]
  rfl

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem real_smooth : ContDiffOn ℝ ∞ (joint K.real) (future L) :=
  Complex.reCLM.contDiff.comp_contDiffOn K.smooth

theorem real_weak (φ : TimeTest e) :
    (∫ p, φ.transpose H.central X P p * joint K.real p ∂ν.prod volume) = 0 := by
  have hint := test_int ν φ K.smooth.continuousOn (φ.transpose_continuous H.central X)
    (φ.transpose_support H.central X (P := P))
  have h := Complex.reCLM.integral_comp_comm hint
  rw [K.weak,map_zero] at h
  simp only [map_smul] at h
  exact h

noncomputable def solution : Solution A ν (onS H.central X P) d where
  kernel := K.real
  mass := K.real_mass
  scale := K.real_scale
  heat := heat_derivative ν H X K.real_smooth K.real_weak

end KernelData
end Heat

end QINilpotent.PaperI.Estimates
