module

public import QINilpotent.PaperI.HeatRepresentations.Theorem

/-! The heat-kernel theorem may be used with the Lebesgue measure of an adapted basis. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped NNReal ContDiff SchwartzMap
open Operator

namespace Heat
universe w

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [MeasurableSpace L] {μ ν : Measure L} [IsTopologicalGroup G] {c d : ℕ}
    {A : GradedScale e} {C : CentralFiltration e c}

/-- Multiplying Haar measure by a positive scalar divides the kernel by
the same scalar. This also preserves the weak equation on space-time. -/
noncomputable def KernelData.rescale (K : KernelData A μ C X P d)
    {t : ℝ≥0} (p : 0 < t) (h : ν = t • μ) : KernelData A ν C X P d where
  kernel r := (t:ℝ)⁻¹ • K.kernel r
  mass := by
    have pos : 0 < (t:ℝ) := p
    simp only [smul_apply,h,integral_smul_nnreal_measure,integral_smul,
      K.mass,NNReal.smul_def,inv_smul_smul₀ pos.ne']
  scale := by
    intro r pr x
    simp only [smul_apply,K.scale r pr,smul_comm (t:ℝ)⁻¹]
  smooth := by
    simp only [smul_apply]
    exact (contDiffOn_const (c := (t:ℝ)⁻¹)).smul K.smooth
  weak := by
    intro φ
    rw [h,Measure.prod_smul_left,integral_smul_nnreal_measure]
    simp only [smul_apply,smul_comm _ (t:ℝ)⁻¹,integral_smul,K.weak,smul_zero]

omit [FiniteDimensional ℝ L] in
theorem change_positivity (h : Operator.Positive μ C.smooth X P)
    {t : ℝ≥0} (e : ν = t • μ) : Operator.Positive ν C.smooth X P := by
  intro φ ψ
  obtain ⟨r,p,k⟩ := h φ ψ
  refine ⟨(t:ℝ)*r,mul_nonneg t.coe_nonneg p,?_⟩
  rw [e,integral_smul_nnreal_measure,k,NNReal.smul_def,Complex.real_smul,Complex.ofReal_mul]

end Heat

end QINilpotent.PaperI.Estimates
